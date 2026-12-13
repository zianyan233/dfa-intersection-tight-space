import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-! ### Cell -/

namespace Addressed

inductive Op
  | probe | next | read | prev | check | close | turn
  | less | guard | more | drop | idle
deriving DecidableEq

inductive State (q : ℕ)
  | data (chosen : Bool) (value : ZMod q)
  | temp (z : ZMod q)
  | failed
  | dead

abbrev Address (q : ℕ) := ZMod q → ZMod q
abbrev Word := List Op
variable {q : ℕ} [NeZero q]

open State Op

def step (f : Address q) : State q → Op → State q
  | data false z, probe => if z = 0 then temp 0 else data false z
  | temp z, next => temp (z+1)
  | temp z, Op.read => temp (f z)
  | temp z, prev => temp (z-1)
  | temp z, check => if z = 0 then temp 0 else failed
  | temp _, close => data true 0
  | failed, close => data false 0
  | data b z, turn => data b (z+1)
  | data true z, Op.less => data true (z-1)
  | data true z, Op.guard => if z=0 then data true 0 else dead
  | data true z, Op.more => data true (z+1)
  | data true z, Op.drop => data false z
  | x, _ => x

def run (f : Address q) (x : State q) (w : Word) := w.foldl (step f) x

omit [NeZero q] in
theorem run_append (f : Address q) (x : State q) (v w : Word) :
    run f x (v ++ w) = run f (run f x v) w := List.foldl_append

omit [NeZero q] in
theorem run_cons (f : Address q) (x : State q) (d : Op) (w : Word) :
    run f x (d::w) = run f (step f x d) w := rfl

theorem tag_count (q : ℕ) [NeZero q] : Nat.card (State q) = 3*q+2 := by
  let E : State q ≃ (Bool × ZMod q) ⊕ (ZMod q ⊕ Bool) := {
    toFun
      | data b x => .inl (b,x)
      | temp x => .inr (.inl x)
      | failed => .inr (.inr false)
      | dead => .inr (.inr true)
    invFun
      | .inl (b,x) => data b x
      | .inr (.inl x) => temp x
      | .inr (.inr false) => failed
      | .inr (.inr true) => dead
    left_inv := by intro x; cases x <;> rfl
    right_inv := by
      rintro (⟨b,x⟩|x|b)
      · rfl
      · rfl
      · cases b <;> rfl
  }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  ring

theorem address_count (q : ℕ) [NeZero q] : Fintype.card (Address q) = q^q := by
  simp [Address,ZMod.card]

omit [NeZero q] in
theorem run_dead (f : Address q) (w : Word) : run f dead w = dead := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [run_cons,show step f dead d = dead by cases d <;> rfl]; exact ih

def one (g : Address q) (i : ZMod q) : Word :=
  List.replicate i.val next ++ [read] ++ List.replicate (g i).val prev ++ [check]

omit [NeZero q] in
theorem forward (f : Address q) (n : ℕ) (z : ZMod q) :
    run f (temp z) (List.replicate n next) = temp (z+(n : ZMod q)) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,run_cons,step,ih,Nat.cast_succ]
    congr 1
    ring

omit [NeZero q] in
theorem reverse (f : Address q) (n : ℕ) (z : ZMod q) :
    run f (temp z) (List.replicate n prev) = temp (z-(n : ZMod q)) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,run_cons,step,ih,Nat.cast_succ]
    congr 1
    ring

theorem one_temp (f g : Address q) (i : ZMod q) :
    run f (temp 0) (one g i) = if f i = g i then temp 0 else failed := by
  rw [one,run_append,run_append,run_append,forward,zero_add,ZMod.natCast_zmod_val]
  change run f (run f (temp (f i)) (List.replicate (g i).val prev)) [check] = _
  rw [reverse,ZMod.natCast_zmod_val]
  change (if f i - g i = 0 then temp 0 else failed) = _
  simp only [sub_eq_zero]

omit [NeZero q] in
theorem stay (f : Address q) (s : State q) (d : Op) (a : step f s d = s) (n : ℕ) :
    run f s (List.replicate n d) = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,run_cons,a,ih]

omit [NeZero q] in
theorem one_skip (f g : Address q) (i : ZMod q) (x : State q)
    (a : step f x next = x) (b : step f x read = x) (c : step f x prev = x)
    (d : step f x check = x) : run f x (one g i) = x := by
  rw [one,run_append,run_append,run_append,stay f x next a]
  change step f (run f (step f x Op.read) (List.replicate (g i).val prev)) check = x
  rw [b,stay f x prev c,d]

def tour (g : Address q) (v : List (ZMod q)) : Word := v.flatMap (one g)

omit [NeZero q] in
theorem tour_skip (f g : Address q) (v : List (ZMod q)) (x : State q)
    (a : step f x next = x) (b : step f x read = x) (c : step f x prev = x)
    (d : step f x check = x) : run f x (tour g v) = x := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change run f x (one g i ++ tour g v) = x
    rw [run_append,one_skip f g i x a b c d,ih]

theorem tour_temp (f g : Address q) (v : List (ZMod q)) :
    run f (temp 0) (tour g v) =
       if (∀ i ∈ v, f i = g i) then temp 0 else failed := by
  induction v with
  | nil => simp [tour,run]
  | cons i v ih =>
    change run f (temp 0) (one g i ++ tour g v) = _
    rw [run_append,one_temp]
    by_cases e : f i = g i
    · rw [if_pos e,ih]
      simp only [List.forall_mem_cons,e,true_and]
    · rw [if_neg e,tour_skip f g v failed rfl rfl rfl rfl]
      simp only [List.forall_mem_cons,e,false_and,if_false]

def coordinates (q : ℕ) : List (ZMod q) := (List.range q).map Nat.cast

theorem all_indices (x : ZMod q) : x ∈ coordinates q :=
  List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.val_lt,x.natCast_zmod_val⟩

theorem tested (f g : Address q) :
    run f (temp 0) (tour g (coordinates q)) = if f = g then temp 0 else failed := by
  rw [tour_temp]
  have eq : (∀ i ∈ coordinates q, f i = g i) ↔ f = g := by
    refine ⟨fun h => funext (fun i => h i (all_indices i)),?_⟩
    rintro rfl _ _
    rfl
  simp only [eq]

end Addressed

/-! ### Select -/

namespace Addressed
open State Op
variable {q : ℕ} [NeZero q]

def pass (g : Address q) : Word :=
  [probe] ++ tour g (coordinates q) ++ [close,turn]

theorem pass_result (f g : Address q) (x : ZMod q) (b : Bool) :
    run f (data b x) (pass g) =
      data (decide (b=true ∨ (f=g ∧ x=0))) (x+1) := by
  rw [pass,run_append,run_append]
  change run f (run f (step f (data b x) Op.probe) (tour g (coordinates q))) [close,turn] = _
  cases b
  · rw [step]
    by_cases h : x = 0
    · rw [if_pos h,tested]
      by_cases e : f=g
      · rw [if_pos e]
        simp only [e,h,and_self,or_true,decide_true]
        rfl
      · rw [if_neg e]
        simp only [e,h,false_and,or_false,Bool.false_eq_true,decide_false]
        rfl
    · rw [if_neg h,tour_skip f g _ (data false x) rfl rfl rfl rfl]
      simp only [h,and_false,or_false,Bool.false_eq_true,decide_false]
      rfl
  · rw [show step f (data true x) probe = data true x from rfl,tour_skip f g _ (data true x) rfl rfl rfl rfl]
    simp only [true_or,decide_true]
    rfl

def rounds (g : Address q) : ℕ → Word
| 0 => []
| n+1 => pass g ++ rounds g n

theorem rounds_result (f g : Address q) (n : ℕ) (x : ZMod q) (b : Bool) :
    ∃ a : Bool, run f (data b x) (rounds g n) = data a (x+(n : ZMod q)) ∧
    (a = true ↔ b = true ∨ (f = g ∧ ∃ j : ℕ, j<n ∧ x+(j : ZMod q) = 0)) := by
  induction n generalizing x b with
  | zero =>
    refine ⟨b,by simp [rounds,run],?_⟩
    simp
  | succ n ih =>
    rw [rounds,run_append,pass_result]
    obtain ⟨a,e,h⟩ := ih (x+1) (decide (b=true ∨ (f=g ∧ x=0)))
    refine ⟨a,?_,?_⟩
    · rw [e,Nat.cast_succ]
      congr 1
      ring
    · rw [h,decide_eq_true_eq]
      constructor
      · rintro ((p|⟨p,u⟩)|⟨p,j,hj,u⟩)
        · exact .inl p
        · exact .inr ⟨p,0,Nat.zero_lt_succ _,by simpa using u⟩
        · refine .inr ⟨p,j+1,Nat.succ_lt_succ hj,?_⟩
          rw [Nat.cast_succ,add_comm (j : ZMod q),←add_assoc]
          exact u
      · rintro (p|⟨p,_|j,hj,u⟩)
        · exact .inl (.inl p)
        · exact .inl (.inr ⟨p,by simpa using u⟩)
        · refine .inr ⟨p,j,Nat.lt_of_succ_lt_succ hj,?_⟩
          rw [Nat.cast_succ,add_comm (j : ZMod q),←add_assoc] at u
          exact u

theorem select (f g : Address q) (x : ZMod q) :
    run f (data false x) (rounds g q) = data (decide (f=g)) x := by
  obtain ⟨a,e,h⟩ := rounds_result f g q x false
  have found : ∃ j : ℕ, j<q ∧ x+(j : ZMod q) = 0 :=
    ⟨(-x).val,(-x).val_lt,by rw [ZMod.natCast_zmod_val,add_neg_cancel]⟩
  simp only [found, and_true,Bool.false_eq_true,false_or] at h
  rw [e,ZMod.natCast_self,add_zero]
  by_cases c : f=g
  · rw [h.mpr c,decide_eq_true c]
  · rw [Bool.eq_false_iff.mpr (mt h.mp c),decide_eq_false c]

def changeTo (d e : ZMod q) : Word :=
  List.replicate d.val Op.less ++ [Op.guard] ++ List.replicate e.val Op.more ++ [Op.drop]

omit [NeZero q] in
theorem lower (f : Address q) (n : ℕ) (z : ZMod q) :
    run f (data true z) (List.replicate n Op.less) = data true (z-(n : ZMod q)) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,run_cons,step,ih,Nat.cast_succ]
    congr 1
    ring

omit [NeZero q] in
theorem raiseValue (f : Address q) (n : ℕ) (z : ZMod q) :
    run f (data true z) (List.replicate n Op.more) = data true (z+(n : ZMod q)) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,run_cons,step,ih,Nat.cast_succ]
    congr 1
    ring

omit [NeZero q] in
theorem unchosen (f : Address q) (x d e : ZMod q) :
    run f (data false x) (changeTo d e) = data false x := by
  rw [changeTo,run_append,run_append,run_append,stay f _ Op.less rfl]
  change run f (run f (data false x) (List.replicate e.val Op.more)) [Op.drop] = _
  rw [stay f _ Op.more rfl]
  rfl

theorem chosen (f : Address q) (x d e : ZMod q) :
    run f (data true x) (changeTo d e) = if x = d then data false e else dead := by
  rw [changeTo,run_append,run_append,run_append,lower,ZMod.natCast_zmod_val]
  change run f (run f (step f (data true (x-d)) Op.guard)
    (List.replicate e.val Op.more)) [Op.drop] = _
  rw [step]
  simp only [sub_eq_zero]
  by_cases h : x=d
  · rw [if_pos h,if_pos h,raiseValue,ZMod.natCast_zmod_val,zero_add]
    rfl
  · rw [if_neg h,if_neg h,run_dead,run_dead]

def packet (g : Address q) (d e : ZMod q) := rounds g q ++ changeTo d e

theorem update (f g : Address q) (x d e : ZMod q) :
    run f (data false x) (packet g d e) =
      if f = g then (if x=d then data false e else dead) else data false x := by
  rw [packet,run_append,select]
  by_cases c : f=g
  · rw [decide_eq_true c,if_pos c,chosen]
  · rw [decide_eq_false c,if_neg c,unchosen]

end Addressed

/-! ### Transcript -/

namespace Addressed
open State

structure Request (I : Type) (q : ℕ) where
  atCell : I
  old : ZMod q
  fresh : ZMod q

abbrev Tape (I : Type) (q : ℕ) := I → ZMod q
variable {I : Type} {q : ℕ} [NeZero q] [DecidableEq I]

def after (u : Request I q) (bank : Tape I q) : Tape I q :=
  fun i => if i = u.atCell then u.fresh else bank i

def Legal : List (Request I q) → Tape I q → Prop
  | [], _ => True
  | u::us, bank => bank u.atCell = u.old ∧ Legal us (after u bank)

def encode (addr : I → Address q) (u : Request I q) : Word :=
  packet (addr u.atCell) u.old u.fresh

def stream (addr : I → Address q) (us : List (Request I q)) := us.flatMap (encode addr)

def passes (addr : I → Address q) (bank : Tape I q) (w : Word) :=
  ∀ i, run (addr i) (data false (bank i)) w ≠ dead

theorem good_packet {addr : I → Address q} (ha : Function.Injective addr)
    (bank : Tape I q) (u : Request I q) (h : bank u.atCell = u.old) (i : I) :
    run (addr i) (data false (bank i)) (encode addr u) = data false (after u bank i) := by
  rw [encode,update]
  by_cases e : i=u.atCell
  · subst i
    rw [if_pos rfl,if_pos h,after,if_pos rfl]
  · rw [if_neg (fun eq => e (ha eq)),after,if_neg e]

omit [DecidableEq I] in
theorem bad_packet (addr : I → Address q) (bank : Tape I q) (u : Request I q)
    (h : bank u.atCell ≠ u.old) :
    run (addr u.atCell) (data false (bank u.atCell)) (encode addr u) = dead := by
  rw [encode,update,if_pos rfl,if_neg h]

theorem transcript {addr : I → Address q} (ha : Function.Injective addr)
    (bank : Tape I q) (us : List (Request I q)) :
    passes addr bank (stream addr us) ↔ Legal us bank := by
  induction us generalizing bank with
  | nil =>
    refine ⟨fun _ => trivial,fun _ i => ?_⟩
    change data false (bank i) ≠ dead
    exact fun h => by cases h
  | cons u us ih =>
    rw [Legal,←ih]
    constructor
    · intro h
      have e : bank u.atCell = u.old := by
        by_contra no
        apply h u.atCell
        change run _ _ (encode addr u ++ stream addr us) = _
        rw [run_append,bad_packet addr bank u no,run_dead]
      refine ⟨e,fun i => ?_⟩
      have h0 := h i
      change run _ _ (encode addr u ++ stream addr us) ≠ _ at h0
      rwa [run_append,good_packet ha _ _ e] at h0
    · rintro ⟨e,h⟩ i
      change run _ _ (encode addr u ++ stream addr us) ≠ _
      rw [run_append,good_packet ha _ _ e]
      exact h i

def projects (C : Word → Prop) (addr : I → Address q)
    (trace : List (Request I q) → Prop) :=
  ∀ w, C w ↔ ∃ us, trace us ∧ stream addr us = w

theorem intersection {addr : I → Address q} (ha : Function.Injective addr)
    (bank : Tape I q) {C : Word → Prop} {trace : List (Request I q) → Prop}
    (hc : projects C addr trace) :
    (∃ w, C w ∧ passes addr bank w) ↔ ∃ us, trace us ∧ Legal us bank := by
  constructor
  · rintro ⟨w,h,p⟩
    obtain ⟨us,t,rfl⟩ := (hc w).mp h
    exact ⟨us,t,(transcript ha _ _).mp p⟩
  · rintro ⟨us,t,l⟩
    exact ⟨_,(hc _).mpr ⟨us,t,rfl⟩,(transcript ha _ _).mpr l⟩

theorem addressable (k q : ℕ) [NeZero q] (size : k ≤ q^q) :
    ∃ addr : Fin k → Address q, Function.Injective addr := by
  let h : Fintype.card (Fin k) ≤ Fintype.card (Address q) := by
    rw [Fintype.card_fin,address_count]
    exact size
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨f, f.injective⟩

end Addressed

/-! ### Helper -/

namespace Addressed
namespace Controller

/-- The letters are the legal transitions of a fixed output program. A program
position includes its finite control. The head motion depends only on its
position and the claimed transition. -/
structure Program (A P J : Type) where
  fromPC : A → P
  toPC : A → P
  allowed : A → J → Bool
  sees : A → Bool
  puts : A → Bool
  move : A → J → J
  finished : P → Bool
  emit : A → Op

abbrev Config (P J : Type) := P × J × (J → Bool)
abbrev Local (P J : Type) := P × J × Bool

variable {A P J : Type} [DecidableEq P] [DecidableEq J]

def snap (x : Config P J) (j : J) : Local P J := (x.1,x.2.1,x.2.2 j)

def advance (m : Program A P J) (a : A) (x : Config P J) : Config P J :=
  (m.toPC a,m.move a x.2.1,fun j => if j = x.2.1 then m.puts a else x.2.2 j)

def conform (m : Program A P J) (x : Config P J) : List A → Prop
  | [] => m.finished x.1 = true
  | a :: w => x.1 = m.fromPC a ∧ m.allowed a x.2.1 = true ∧ x.2.2 x.2.1 = m.sees a ∧ conform m (advance m a x) w

def localStep (m : Program A P J) (j : J) : Option (Local P J) → A → Option (Local P J)
  | none,_ => none
  | some (p,h,b),a =>
    if p = m.fromPC a ∧ m.allowed a h = true ∧ (j = h → b = m.sees a) then
      some (m.toPC a,m.move a h,if j = h then m.puts a else b)
    else none

def finalState (m : Program A P J) : Option (Local P J) → Prop
  | none => False
  | some (p,_,_) => m.finished p = true

def test (m : Program A P J) (j : J) (s : Option (Local P J)) (w : List A) :=
  finalState m (w.foldl (localStep m j) s)

theorem none_reject (m : Program A P J) (j : J) (w : List A) :
    ¬test m j none w := by
  induction w with
  | nil => exact fun h => h
  | cons a w ih => exact ih

theorem snapshots (m : Program A P J) (x : Config P J) (a : A)
    (p : x.1 = m.fromPC a) (g : m.allowed a x.2.1 = true) (r : x.2.2 x.2.1 = m.sees a) (j : J) :
    localStep m j (some (snap x j)) a = some (snap (advance m a x) j) := by
  have k : j = x.2.1 → x.2.2 j = m.sees a := by rintro rfl; exact r
  rw [snap,localStep,if_pos ⟨p,g,k⟩]; rfl

theorem active (m : Program A P J) (x : Config P J) (a : A) (w : List A)
    (h : test m x.2.1 (some (snap x x.2.1)) (a :: w)) :
    x.1 = m.fromPC a ∧ m.allowed a x.2.1 = true ∧ x.2.2 x.2.1 = m.sees a := by
  by_contra hn
  apply none_reject m x.2.1 w
  change test m _ (localStep m x.2.1 (some (snap x x.2.1)) a) w at h
  have k : ¬ (x.1 = m.fromPC a ∧ m.allowed a x.2.1 = true ∧ (x.2.1 = x.2.1 → x.2.2 x.2.1 = m.sees a)) :=
    fun t => hn ⟨t.1,t.2.1,t.2.2 rfl⟩
  rw [snap,localStep,if_neg k] at h
  exact h

def accepted (m : Program A P J) (x : Config P J) (w : List A) :=
  ∀ j, test m j (some (snap x j)) w

theorem simulate (m : Program A P J) (x : Config P J) (w : List A) :
    accepted m x w ↔ conform m x w := by
  induction w generalizing x with
  | nil => exact ⟨fun h => h x.2.1,fun h _ => h⟩
  | cons a w ih =>
    rw [conform,←ih]
    constructor
    · intro h
      obtain ⟨p,g,r⟩ := active m x a w (h x.2.1)
      refine ⟨p,g,r,fun j => ?_⟩
      rw [←snapshots m x a p g r]
      exact h j
    · rintro ⟨p,g,r,h⟩ j
      change test m j (localStep m j (some (snap x j)) a) w
      rw [snapshots m x a p g r]
      exact h j

theorem helper_count (P J : Type) [Fintype P] [Fintype J] :
    Fintype.card (Option (Local P J)) = Fintype.card P * (Fintype.card J * 2) + 1 := by
  simp [Local]

end Controller
end Addressed

/-! ### Binary -/

namespace Addressed
namespace Binary

abbrev Bits := List Bool
abbrev Buffer (S : Type) (t : ℕ) := Option (S × Fin t)

variable {A S : Type} {t : ℕ} [NeZero t]

def code (e : A ≃ Fin t) (w : List A) : Bits :=
  w.flatMap (fun a => List.replicate (e a).val true ++ [false])

def decode (e : A ≃ Fin t) (c : Fin t) : Bits → Option (List A)
  | [] => if c.val = 0 then some [] else none
  | true::bs => if h : c.val+1 < t then decode e ⟨_,h⟩ bs else none
  | false::bs => (decode e 0 bs).map (List.cons (e.symm c))

def jump (e : A ≃ Fin t) (d : S → A → S) : Buffer S t → Bool → Buffer S t
  | none,_ => none
  | some (s,c),true => if h : c.val + 1 < t then some (s,⟨c.val+1,h⟩) else none
  | some (s,c),false => some (d s (e.symm c),0)

def finalTest (B : S → Prop) : Buffer S t → Prop
  | none => False
  | some (s,c) => c.val = 0 ∧ B s

def bin (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop)
    (seed : Buffer S t) (bs : Bits) := finalTest B (bs.foldl (jump e d) seed)

theorem sink (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop) (bs : Bits) :
    ¬ bin e d B none bs := by
  induction bs with
  | nil => exact fun h => h
  | cons b bs ih => exact ih

theorem exact_simulation (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop)
    (s : S) (c : Fin t) (bs : Bits) :
    bin e d B (some (s,c)) bs ↔
      ∃ w, decode e c bs = some w ∧ B (w.foldl d s) := by
  induction bs generalizing c s with
  | nil =>
    change (c.val=0 ∧ B s) ↔ _
    by_cases h : c.val=0 <;> simp [decode,h]
  | cons b bs ih =>
    change bin e d B (jump e d (some (s,c)) b) bs ↔ _
    cases b with
    | true =>
      by_cases h : c.val+1<t
      · rw [jump,dif_pos h,decode,dif_pos h]; exact ih _ _
      · rw [jump,dif_neg h,decode,dif_neg h]
        simp [sink]
    | false =>
      rw [jump,ih,decode]
      cases h : decode e 0 bs with
      | none => simp
      | some v => simp

theorem read_ones (e : A ≃ Fin t) (c : Fin t) (n : ℕ)
    (h : c.val+n < t) (bs : Bits) :
    decode e c (List.replicate n true ++ bs) = decode e ⟨_,h⟩ bs := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have k : c.val+1<t := by omega
    have u : (⟨_,k⟩ : Fin t).val + n < t := by simp; omega
    rw [List.replicate_succ,List.cons_append,decode,dif_pos k,ih _ u]
    congr 1
    apply Fin.ext
    simp
    omega

theorem inverse (e : A ≃ Fin t) (w : List A) : decode e 0 (code e w) = some w := by
  induction w with
  | nil => simp [decode,code]
  | cons a w ih =>
    have h : (0 : Fin t).val + (e a).val < t := by simp
    change decode e 0 ((List.replicate _ true ++ [false]) ++ code e w) = _
    rw [List.append_assoc,read_ones e _ _ h]
    have k : (⟨_,h⟩ : Fin t) = e a := Fin.ext (by simp)
    rw [k,List.cons_append,List.nil_append,decode,ih]
    simp

theorem recover (e : A ≃ Fin t) (c : Fin t) (bs : Bits) (w : List A)
    (h : decode e c bs = some w) :
    List.replicate c.val true ++ bs = code e w := by
  induction bs generalizing c w with
  | nil =>
    by_cases k : c.val=0
    · simp [decode,k] at h
      rw [h,k]
      rfl
    · simp [decode,k] at h
  | cons b bs ih =>
    cases b with
    | true =>
      rw [decode] at h
      split at h
      · rename_i k
        have t0 := ih _ _ h
        change List.replicate (c.val+1) true ++ _ = _ at t0
        rwa [List.replicate_succ',List.append_assoc,List.singleton_append] at t0
      · contradiction
    | false =>
      rw [decode] at h
      cases k : decode e 0 bs with
      | none => simp [k] at h
      | some v =>
        simp [k] at h
        have t0 : bs = code e v := ih _ _ k
        rw [←h,t0]
        simp [code]

theorem compile (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop)
    (s : S) (w : List A) :
    bin e d B (some (s,0)) (code e w) ↔ B (w.foldl d s) := by
  rw [exact_simulation,inverse]
  simp

omit [NeZero t] in
theorem code_len (e : A ≃ Fin t) (w : List A) : w.length ≤ (code e w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change _ ≤ ((List.replicate (e a).val true ++ [false]) ++ code e w).length
    simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega

omit [NeZero t] in
theorem bin_count (S : Type) (t : ℕ) [Fintype S] :
    Fintype.card (Buffer S t) = Fintype.card S * t + 1 := by
  simp [Buffer]

end Binary
end Addressed

/-! ### Compose -/

namespace Addressed.Controller
open State Binary
variable {I A P J : Type} {q t : ℕ} [NeZero q] [NeZero t]
variable [DecidableEq P] [DecidableEq J] [DecidableEq I]

def output (m : Program A P J) (w : List A) :=
  (w.map m.emit).filter (· != Op.idle)

def bankStep (m : Program A P J) (f : Address q) (s : State q) (a : A) :=
  step f s (m.emit a)

omit [NeZero q] [DecidableEq P] [DecidableEq J] in
theorem ignore_silence (m : Program A P J) (f : Address q) (s : State q) (w : List A) :
    w.foldl (bankStep m f) s = run f s (output m w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons,ih,bankStep]
    by_cases h : m.emit a = Op.idle
    · have k : step f s Op.idle = s := by cases s with
      | data b _ => cases b <;> rfl
      | _ => rfl
      rw [h,k]
      simp [output,h]
    · simp [output,h,run_cons]

def common (e : A ≃ Fin t) (m : Program A P J) (x : Config P J)
    (addr : I → Address q) (bank : Tape I q) (bs : Bits) :=
  (∀ j, bin e (localStep m j) (finalState m) (some (some (snap x j),0)) bs) ∧
  (∀ i, bin e (bankStep m (addr i)) (· ≠ dead) (some (data false (bank i),0)) bs)

omit [NeZero q] [DecidableEq I] in
theorem common_on_code (e : A ≃ Fin t) (m : Program A P J) (x : Config P J)
    (addr : I → Address q) (bank : Tape I q) (w : List A) :
    common e m x addr bank (code e w) ↔ conform m x w ∧ passes addr bank (output m w) := by
  rw [common,←simulate]
  simp only [compile,ignore_silence]
  rfl

omit [NeZero q] [DecidableEq I] in
theorem common_exact (e : A ≃ Fin t) (m : Program A P J) (x : Config P J)
    (addr : I → Address q) (bank : Tape I q) (bs : Bits) :
    common e m x addr bank bs ↔
      ∃ w, code e w = bs ∧ conform m x w ∧ passes addr bank (output m w) := by
  constructor
  · intro h
    obtain ⟨w,k,_⟩ := (exact_simulation _ _ _ _ _ _).mp (h.1 x.2.1)
    have r : bs = code e w := recover e 0 bs w k
    rw [r] at h
    exact ⟨w,r.symm,(common_on_code e m x addr bank w).mp h⟩
  · rintro ⟨w,rfl,h⟩
    exact (common_on_code _ _ _ _ _ _).mpr h

def prints (m : Program A P J) (x : Config P J) (v : Word) :=
  ∃ w, conform m x w ∧ output m w = v

theorem binary_reduction (e : A ≃ Fin t) (m : Program A P J) (x : Config P J)
    {addr : I → Address q} (ha : Function.Injective addr) (bank : Tape I q)
    {tr : List (Request I q) → Prop} (h : projects (prints m x) addr tr) :
    (∃ bs, common e m x addr bank bs) ↔ ∃ us, tr us ∧ Legal us bank := by
  rw [←intersection ha bank h]
  constructor
  · rintro ⟨bs,k⟩
    obtain ⟨w,_,legal,pass⟩ := (common_exact e m x addr bank bs).mp k
    exact ⟨_,⟨w,legal,rfl⟩,pass⟩
  · rintro ⟨_,⟨w,legal,rfl⟩,pass⟩
    exact ⟨_,(common_on_code e m x addr bank w).mpr ⟨legal,pass⟩⟩

/-- Rigidity need only hold on successful traces, not on branches that
eventually make a false read. -/
def uniquePrint (m : Program A P J) (x : Config P J) (v : Word) :=
  ∀ w z, conform m x w → conform m x z → output m w = v → output m z = v → w = z

theorem singleton (e : A ≃ Fin t) (m : Program A P J) (x : Config P J)
    {addr : I → Address q} (ha : Function.Injective addr) (bank : Tape I q)
    {tr : List (Request I q) → Prop} (h : projects (prints m x) addr tr)
    (us : List (Request I q)) (u : tr us ∧ Legal us bank)
    (k : ∀ vs, tr vs → Legal vs bank → vs = us)
    (uniq : uniquePrint m x (stream addr us)) :
    ∃ bs, (stream addr us).length ≤ bs.length ∧
      ∀ ds, common e m x addr bank ds ↔ ds = bs := by
  obtain ⟨w,ok,r⟩ := (h _).mpr ⟨us,u.1,rfl⟩
  refine ⟨code e w,?_,fun ds => ⟨?_,?_⟩⟩
  · rw [←r]
    refine le_trans ?_ (code_len _ _)
    simpa only [output,List.length_map] using List.length_filter_le (fun a => a != Op.idle) (w.map m.emit)
  · intro hd
    obtain ⟨z,rfl,v,p⟩ := (common_exact _ _ _ _ _ _).mp hd
    obtain ⟨vs,t,a⟩ := (h _).mp ⟨z,v,rfl⟩
    rw [←a] at p
    have eq : vs = us := k vs t ((transcript ha _ _).mp p)
    subst vs
    rw [uniq z w v ok a.symm r]
  · rintro rfl
    rw [common_on_code,r,transcript ha]
    exact ⟨ok,u.2⟩

end Addressed.Controller

/-! ### Tape -/

namespace Addressed.Machine

/-- P can contain both a state and a valid head position. B indexes bits in
one block and I indexes the blocks. The control and input positions are
handled by an output program, not stored inside the addressed DFAs. -/
structure Reader (P I B : Type) where
  block : P → I
  bit : P → B
  move : P → Bool → Bool → P → Prop
  endOK : P → Prop

variable {P I B : Type} {q : ℕ} [NeZero q] [DecidableEq I] [DecidableEq B]

abbrev Memory (I B : Type) := I → B → Bool

def replace (u : B → Bool) (b : B) (y : Bool) := fun z => if z=b then y else u z

def store (m : Reader P I B) (p : P) (u : Memory I B) (y : Bool) : Memory I B :=
  fun i => if i=m.block p then replace (u i) (m.bit p) y else u i

inductive Halts (m : Reader P I B) : P → Memory I B → Prop
  | stop {p u} (hp : m.endOK p) : Halts m p u
  | step {p u y r} (h : m.move p (u (m.block p) (m.bit p)) y r)
      (hs : Halts m r (store m p u y)) : Halts m p u

def pack (D : ZMod q ≃ (B → Bool)) (u : Memory I B) : Tape I q := fun i => D.symm (u i)

def access (m : Reader P I B) (D : ZMod q ≃ (B → Bool)) (p : P) (d : ZMod q) (y : Bool) :
    Request I q := ⟨m.block p,d,D.symm (replace (D d) (m.bit p) y)⟩

inductive Writes (m : Reader P I B) (D : ZMod q ≃ (B → Bool)) :
    P → List (Request I q) → Prop
  | stop {p} (hp : m.endOK p) : Writes m D p []
  | step {p d y r us} (h : m.move p (D d (m.bit p)) y r)
      (hs : Writes m D r us) : Writes m D p (access m D p d y :: us)

omit [NeZero q] in
theorem pack_modify (m : Reader P I B) (D : ZMod q ≃ (B → Bool)) (p : P) (u : Memory I B) (y : Bool) :
    after (access m D p (pack D u (m.block p)) y) (pack D u) = pack D (store m p u y) := by
  funext i
  by_cases e : i=m.block p <;> simp [pack,store,after,access,e]

omit [NeZero q] in
theorem encode_trace (m : Reader P I B) (D : ZMod q ≃ (B → Bool)) {p : P} {u : Memory I B}
    (h : Halts m p u) : ∃ us, Writes m D p us ∧ Legal us (pack D u) := by
  induction h with
  | stop hp => exact ⟨[],.stop hp,trivial⟩
  | @step p u y r hm _ ih =>
    obtain ⟨us,hw,hl⟩ := ih
    refine ⟨access m D p (pack D u (m.block p)) y :: us,.step ?_ hw,?_⟩
    · simpa only [pack,Equiv.apply_symm_apply] using hm
    · rw [Legal,pack_modify]
      exact ⟨rfl,hl⟩

omit [NeZero q] in
theorem decode_trace (m : Reader P I B) (D : ZMod q ≃ (B → Bool)) {p : P} (u : Memory I B)
    {us : List (Request I q)} (h : Writes m D p us) (l : Legal us (pack D u)) : Halts m p u := by
  induction h generalizing u with
  | stop hp => exact .stop hp
  | @step p d y r us hm hw ih =>
    rw [Legal] at l
    have e : pack D u (m.block p) = d := l.1
    subst d
    rw [pack_modify] at l
    simp only [pack,Equiv.apply_symm_apply] at hm
    exact .step hm (ih _ l.2)

open Controller in
theorem binary_machine {A R J : Type} [DecidableEq R] [DecidableEq J]
    {t : ℕ} [NeZero t] (e : A ≃ Fin t) (c : Program A R J) (x : Config R J)
    (m : Reader P I B) (D : ZMod q ≃ (B → Bool))
    {addr : I → Address q} (ha : Function.Injective addr)
    (p : P) (u : Memory I B) (hc : projects (prints c x) addr (Writes m D p)) :
    (∃ bs, common e c x addr (pack D u) bs) ↔ Halts m p u := by
  rw [binary_reduction e c x ha _ hc]
  exact ⟨fun ⟨_,hw,hl⟩ => decode_trace m D u hw hl,encode_trace m D⟩

theorem bits (q h : ℕ) [NeZero q] (e : q=2^h) :
    Nonempty (ZMod q ≃ (Fin h → Bool)) := by
  apply Fintype.card_eq.mp
  simp [ZMod.card,e]

end Addressed.Machine

/-! ### Odometer -/

namespace Addressed.Counter

variable {I : Type} {q : ℕ} [NeZero q] [DecidableEq I]
abbrev Job (I : Type) (q : ℕ) := List (Request I q)

def inc (i : I) (d : ZMod q) : Request I q := ⟨i,d,d+1⟩

def finish : Job I q → Tape I q → Tape I q
  | [],bank => bank
  | u::us,bank => finish us (after u bank)

omit [NeZero q] in
theorem fin_append (a b : Job I q) (bank : Tape I q) :
    finish (a ++ b) bank = finish b (finish a bank) := by
  induction a generalizing bank with
  | nil => rfl
  | cons u a ih => exact ih _

omit [NeZero q] in
theorem legal_append (a b : Job I q) (bank : Tape I q) :
    Legal (a ++ b) bank ↔ Legal a bank ∧ Legal b (finish a bank) := by
  induction a generalizing bank with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | cons u a ih =>
    rw [List.cons_append,Legal,ih,Legal,finish,and_assoc]

/-- Run a lower-digit subroutine and try to increment digit i. Repeat
until it wraps. The purported old values are free choices of the program. -/
inductive Loop (i : I) (lower : Job I q → Prop) : Job I q → Prop
  | stop (a : Job I q) (d : ZMod q) (ok : lower a) (wraps : d + 1 = 0) :
      Loop i lower (a ++ [inc i d])
  | more (a : Job I q) (d : ZMod q) (b : Job I q) (ok : lower a)
      (again : d+1 ≠ 0) (tail : Loop i lower b) : Loop i lower (a ++ inc i d :: b)

def schedule : List I → Job I q → Prop
  | [] => (· = [])
  | i :: xs => Loop i (schedule xs)

omit [NeZero q] [DecidableEq I] in
theorem peel {i : I} {lower : Job I q → Prop} {v : Job I q}
    (h : Loop i lower v) :
    ∃ a d b, v = a ++ inc i d :: b ∧ lower a ∧
       (d+1=0 → b=[]) ∧ (d+1≠0 → Loop i lower b) := by
  cases h with
  | stop a d al e => exact ⟨a,d,[],rfl,al,fun _ => rfl,fun p => (p e).elim⟩
  | more a d b al e k => exact ⟨a,d,b,rfl,al,fun p => (e p).elim,fun _ => k⟩

def uniqueJob (lang : Job I q → Prop) (initial final : Tape I q) (n : ℕ) :=
  ∃ u, lang u ∧ Legal u initial ∧ finish u initial = final ∧ n ≤ u.length ∧
    ∀ v, lang v → Legal v initial → v = u

omit [NeZero q] in
theorem unique_loop (i : I) (lower : Job I q → Prop)
    (b : Tape I q) (n : ℕ)
    (ha : uniqueJob lower b b n)
    (final : Tape I q) (k : ℕ)
    (h : if b i + 1 = 0 then final = after (inc i (b i)) b ∧ k = 0
         else uniqueJob (Loop i lower) (after (inc i (b i)) b) final k) :
    uniqueJob (Loop i lower) b final (n+1+k) := by
  obtain ⟨a,al,ok,fa,sz,un⟩ := ha
  obtain ⟨t,tok,tf,ts,tl,tu⟩ :
      ∃ t, Legal t (after (inc i (b i)) b) ∧ finish t (after (inc i (b i)) b) = final ∧
        k ≤ t.length ∧ Loop i lower (a ++ inc i (b i) :: t) ∧
        ∀ v,
          (b i + 1 = 0 → v = []) → (b i + 1 ≠ 0 → Loop i lower v) →
          Legal v (after (inc i (b i)) b) → v = t := by
    split at h
    · rename_i e
      exact ⟨[],trivial,h.1.symm,h.2.le,.stop a _ al e,fun _ e0 _ _ => e0 e⟩
    · rename_i ne
      obtain ⟨t,ts,tok,tf,sz,tu⟩ := h
      exact ⟨t,tok,tf,sz,.more a _ t al ne ts,fun v _ cn p => tu v (cn ne) p⟩
  refine ⟨_,tl,?_,?_,?_,?_⟩
  · rw [legal_append,fa]
    exact ⟨ok,rfl,tok⟩
  · rw [fin_append,fa]; exact tf
  · rw [List.length_append,List.length_cons]; omega
  · intro v vl vok
    obtain ⟨c,d,w,rfl,cl,cn,ct⟩ := peel vl
    rw [legal_append] at vok
    have r := un c cl vok.1
    subst c
    rw [fa,Legal] at vok
    have eq : b i = d := vok.2.1
    subst d
    rw [tu w cn ct vok.2.2]

end Addressed.Counter

/-! ### Overflow -/

namespace Addressed.Counter
variable {I : Type} {q : ℕ} [NeZero q] [DecidableEq I]

def lag (b : Tape I q) (i : I) (n : ℕ) : Tape I q :=
  fun j => if j=i then -(n : ZMod q) else b j

omit [NeZero q] in
theorem countdown (b : Tape I q) (i : I) (n : ℕ) : lag b i (n+1) i + 1 = -(n : ZMod q) := by
  rw [lag,if_pos rfl,Nat.cast_succ]
  ring

omit [NeZero q] in
theorem advanceLag (b : Tape I q) (i : I) (n : ℕ) :
    after (inc i (lag b i (n+1) i)) (lag b i (n+1)) = lag b i n := by
  funext j
  change (if j=i then lag b i (n+1) i + 1 else lag b i (n+1) j) = _
  rw [countdown]
  by_cases e : j=i <;> simp [lag,e]

omit [NeZero q] in
theorem lag0 (b : Tape I q) (i : I) (h : b i = 0) : lag b i 0 = b := by
  funext j
  by_cases e : j=i <;> simp [lag,e,h]

omit [NeZero q] in
theorem lagq (b : Tape I q) (i : I) (h : b i = 0) : lag b i q = b := by
  funext j
  by_cases e : j=i <;> simp [lag,e,h]

omit [NeZero q] in
theorem full_cycle (b : Tape I q) (i : I) (hi : b i = 0) (n : ℕ)
    (L : Job I q → Prop) (hl : ∀ k, uniqueJob L (lag b i k) (lag b i k) n)
    (k : ℕ) (hk : 0 < k) (small : k ≤ q) :
    uniqueJob (Loop i L) (lag b i k) b ((n+1)*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm ((n+1)*k) (n+1)]
    apply unique_loop i L _ n (hl (k+1))
    rw [countdown,advanceLag]
    by_cases e : k=0
    · subst k
      simp [lag0 b i hi]
    · have pos : k < q := by omega
      have nz : -(k : ZMod q) ≠ 0 := by
        rw [neg_ne_zero,ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) pos
      rw [if_neg nz]
      exact ih (by omega) (by omega)

def capacity (q n : ℕ) : ℕ := if n=0 then 0 else q^n

theorem long_unique (xs : List I) (nd : xs.Nodup) (b : Tape I q)
    (zero : ∀ j ∈ xs, b j = 0) : uniqueJob (schedule xs) b b (capacity q xs.length) := by
  induction xs generalizing b with
  | nil => exact ⟨[],rfl,trivial,rfl,Nat.le_refl _,fun _ h _ => h⟩
  | cons i is ih =>
    obtain ⟨absent,nd0⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,hj⟩ := List.forall_mem_cons.mp zero
    have aux : ∀ k, uniqueJob (schedule is) (lag b i k) (lag b i k) (capacity q is.length) := by
      intro k
      apply ih nd0
      intro j in0
      have ne : j≠i := by rintro rfl; contradiction
      rw [lag,if_neg ne,hj _ in0]
    have h := full_cycle b i hi _ _ aux q (NeZero.pos q) le_rfl
    rw [lagq _ _ hi] at h
    obtain ⟨w,t,l,f,sz,u⟩ := h
    refine ⟨w,t,l,f,le_trans ?_ sz,u⟩
    rw [List.length_cons,capacity,if_neg (Nat.succ_ne_zero _),pow_succ]
    apply Nat.mul_le_mul_right
    rw [capacity]
    split
    · rename_i e; rw [e,pow_zero]; exact le_rfl
    · omega

omit [NeZero q] [DecidableEq I] in
theorem stream_len (addr : I → Address q) (us : Job I q) :
    us.length ≤ (stream addr us).length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    change _ ≤ (encode addr u ++ stream addr us).length
    simp only [List.length_append,encode,packet,changeTo,List.length_cons,List.length_nil]
    omega

open Controller in
theorem unique_binary {A P J : Type} [DecidableEq P] [DecidableEq J]
    {t : ℕ} [NeZero t] (e : A ≃ Fin t) (m : Program A P J) (x : Config P J)
    {addr : I → Address q} (ha : Function.Injective addr) (xs : List I)
    (nd : xs.Nodup) (ne : xs ≠ [])
    (hp : projects (prints m x) addr (schedule xs))
    (det : ∀ u, schedule xs u → Legal u (fun _ => 0) → uniquePrint m x (stream addr u)) :
    ∃ bs, q^xs.length ≤ bs.length ∧
      ∀ ds, common e m x addr (fun _ => 0) ds ↔ ds = bs := by
  obtain ⟨u,t,l,_,sz,k⟩ := long_unique xs nd (q:=q) (fun _ => 0) (fun _ _ => rfl)
  obtain ⟨a,len,r⟩ := singleton e m x ha _ hp u ⟨t,l⟩ k (det _ t l)
  rw [capacity,if_neg (fun e => ne (List.length_eq_zero_iff.mp e))] at sz
  exact ⟨a,sz.trans ((stream_len addr u).trans len),r⟩

end Addressed.Counter

/-! ### Count -/

namespace Addressed.Count

variable {V : Type} [Fintype V]
noncomputable section
open Classical

def ball (z : V) (E : V → V → Prop) : ℕ → Finset V
  | 0 => {z}
  | n+1 => Finset.univ.filter fun y => ∃ x ∈ ball z E n, x = y ∨ E x y

variable (z : V) (E : V → V → Prop)

theorem start : (ball z E 0).card = 1 := by simp [ball]

theorem next_iff (n : ℕ) (y : V) :
    y ∈ ball z E (n+1) ↔ ∃ x ∈ ball z E n, x=y ∨ E x y := by simp [ball]

theorem asc (n : ℕ) : ball z E n ⊆ ball z E (n+1) :=
  fun y h => (next_iff z E n y).mpr ⟨y,h,Or.inl rfl⟩

theorem stable (n : ℕ) : ball z E n = ball z E (n+1) ∨ n+1 ≤ (ball z E n).card := by
  induction n with
  | zero => exact Or.inr (start z E).ge
  | succ n ih =>
    by_cases h : ball z E n = ball z E (n+1)
    · left
      apply Finset.ext
      intro x
      rw [next_iff,next_iff,←h]
    · right
      by_contra hn
      exact h (Finset.eq_of_subset_of_card_le (asc z E n)
        (le_trans (Nat.le_of_lt_succ (not_le.mp hn)) (ih.resolve_left h)))

theorem settled :
    ball z E (Fintype.card V) = ball z E (Fintype.card V+1) := by
  apply (stable z E _).resolve_right
  exact fun h => Nat.not_succ_le_self _ (h.trans (Finset.card_le_univ _))

theorem reach_bound (y : V) :
    (∃ i, y ∈ ball z E i) ↔ y ∈ ball z E (Fintype.card V) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨i,h⟩
  induction i generalizing y with
  | zero =>
    have aux (n : ℕ) : y ∈ ball z E n := by
      induction n with
      | zero => exact h
      | succ n ih => exact asc z E n ih
    exact aux _
  | succ i ih =>
    obtain ⟨x,k,d⟩ := (next_iff z E i y).mp h
    rw [settled z E]
    exact (next_iff z E _ _).mpr ⟨x,ih _ k,d⟩

/-- S is a semantic record of streamed guesses. The test guesses membership
during a canonical scan and never needs to store this whole set. -/
def valid (n c : ℕ) (S : Finset V) := S.card = c ∧ S ⊆ ball z E n

def row (n c : ℕ) (y : V) (b : Prop) :=
  ∃ S, valid z E n c S ∧ (b ↔ ∃ x ∈ S, x=y ∨ E x y)

def layer (n c d : ℕ) :=
  ∃ T : Finset V, T.card = d ∧ ∀ y, row z E n c y (y ∈ T)

def checked : ℕ → ℕ → Prop
  | 0, c => c=1
  | n+1, d => ∃ c, checked n c ∧ layer z E n c d

theorem all_forced (n : ℕ) (S : Finset V) :
    valid z E n (ball z E n).card S ↔ S = ball z E n := by
  constructor
  · rintro ⟨e,h⟩
    exact Finset.eq_of_subset_of_card_le h e.ge
  · rintro rfl; exact ⟨rfl,Finset.Subset.refl _⟩

theorem forced_row (n : ℕ) (y : V) (b : Prop) :
    row z E n (ball z E n).card y b ↔ (b ↔ y ∈ ball z E (n+1)) := by
  simp only [row,all_forced,next_iff,exists_eq_left]

theorem forced_layer (n d : ℕ) :
    layer z E n (ball z E n).card d ↔ d = (ball z E (n+1)).card := by
  simp only [layer,forced_row]
  constructor
  · rintro ⟨T,rfl,h⟩
    rw [Finset.ext h]
  · rintro rfl
    exact ⟨_,rfl,fun _ => Iff.rfl⟩

theorem inductive_count (n c : ℕ) : checked z E n c ↔ c=(ball z E n).card := by
  induction n generalizing c with
  | zero => rw [checked,start]
  | succ n ih => simp only [checked,ih,exists_eq_left,forced_layer]

def reject (endOK : V → Prop) :=
  ∃ c, checked z E (Fintype.card V) c ∧ ∃ S, valid z E (Fintype.card V) c S ∧ ∀ x ∈ S, ¬endOK x

theorem rejection_exact (endOK : V → Prop) :
    reject z E endOK ↔ ¬∃ x, (∃ n, x ∈ ball z E n) ∧ endOK x := by
  simp only [reject,inductive_count,exists_eq_left,all_forced,reach_bound,not_exists,not_and]

end
end Addressed.Count

/-! ### Shortest -/

namespace Addressed.Product
variable {A V : Type} [Fintype V]

def edge (d : V → A → V) (x y : V) := ∃ a, d x a = y

theorem path_word (d : V → A → V) (x y : V) (n : ℕ) :
    y ∈ Count.ball x (edge d) n ↔ ∃ w : List A, w.length ≤ n ∧ w.foldl d x = y := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      simp only [Count.ball,Finset.mem_singleton] at h
      exact ⟨[],le_rfl,h.symm⟩
    · rintro ⟨w,h,rfl⟩
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
      simp [Count.ball]
  | succ n ih =>
    rw [Count.next_iff]
    constructor
    · rintro ⟨z,h,e⟩
      obtain ⟨u,k,rfl⟩ := (ih z).mp h
      rcases e with rfl|⟨a,rfl⟩
      · exact ⟨u,k.trans (Nat.le_succ _),rfl⟩
      · exact ⟨u++[a],by simp [k],by simp⟩
    · rintro ⟨u,k,rfl⟩
      cases u using List.reverseRecOn with
      | nil => exact ⟨x,(ih _).mpr ⟨[],Nat.zero_le _,rfl⟩,Or.inl rfl⟩
      | append_singleton u a =>
        simp only [List.length_append,List.length_singleton,Nat.succ_le_succ_iff] at k
        exact ⟨_,(ih _).mpr ⟨u,k,rfl⟩,Or.inr ⟨a,by simp⟩⟩

theorem bounded (d : V → A → V) (x : V) (w : List A) :
    ∃ v : List A, v.length ≤ Fintype.card V ∧ v.foldl d x = w.foldl d x :=
  (path_word _ _ _ _).mp ((Count.reach_bound _ _ _).mp
    ⟨w.length,(path_word _ _ _ _).mpr ⟨w,le_rfl,rfl⟩⟩)

variable {I : Type} {S : I → Type}

def parallel (d : ∀ i, S i → A → S i) (x : ∀ i, S i) (a : A) (i : I) :=
  d i (x i) a

theorem coord (d : ∀ i, S i → A → S i) (x : ∀ i, S i) (w : List A) (i : I) :
    w.foldl (parallel d) x i = w.foldl (d i) (x i) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

theorem product_bound [Fintype I] [∀ i, Fintype (S i)] (d : ∀ i, S i → A → S i)
    (x : ∀ i, S i) (w : List A) :
    ∃ v : List A, v.length ≤ ∏ i, Fintype.card (S i) ∧
      ∀ i, v.foldl (d i) (x i) = w.foldl (d i) (x i) := by
  classical
  obtain ⟨v,h,e⟩ := bounded (parallel d) x w
  rw [Fintype.card_pi] at h
  refine ⟨v,h,fun i => ?_⟩
  rw [←coord,←coord,e]

end Addressed.Product

/-! ### Packing -/

namespace Addressed.Packing

def width (m : ℕ) := Nat.clog 2 m
def descriptor (m : ℕ) := (2*m+1) * (1 + width m)

theorem desk (m : ℕ) : m ≤ descriptor m := by
  have h : (2*m+1) * 1 ≤ descriptor m :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

theorem expand (r u v : ℕ) (hr : 0 < r) (hu : r ≤ 2^u) :
    width v ≤ u + v/r := by
  apply (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr
  rw [pow_add]
  have t : v ≤ r*(v/r+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.div_add_mod v r
    have k := Nat.mod_lt v hr
    omega
  exact t.trans (Nat.mul_le_mul hu Nat.lt_two_pow_self)

theorem cost (r u m c : ℕ) (hr : 0 < r) (hu : r ≤ 2^u) (mc : m≤c) :
    r * width m ≤ (if c < r then r*u else 0) + (u+1)*c := by
  have wc : width m ≤ width c := Nat.clog_mono_right _ mc
  split
  · rename_i a
    have g := (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr (a.le.trans hu)
    exact le_trans (Nat.mul_le_mul_left r (wc.trans g)) (Nat.le_add_right _ _)
  · rename_i a
    rw [Nat.zero_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm u c]
    refine le_trans (Nat.mul_le_mul_left r (wc.trans (expand _ _ _ hr hu))) ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (not_lt.mp a)) (Nat.mul_div_le c r)

theorem padded {u v : List Bool} (D : ℕ) (h : u.length ≤ D) (k : v.length ≤ D)
    (e : (fun i : Fin D => u[i.val]?) = (fun i : Fin D => v[i.val]?)) :
    u=v := by
  apply List.ext_getElem?
  intro i
  by_cases a : i<D
  · exact congrFun e ⟨i,a⟩
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

variable {I : Type} [Fintype I]
open Finset

theorem packing (files : I → List Bool) (distinct : Function.Injective files)
    (m c : I → ℕ) (mc : ∀ i, m i ≤ c i) (r u D : ℕ)
    (hr : 0<r) (hu : r ≤ 2^u) (short : ∀ i, c i<r → (files i).length ≤ D) :
    r * (∑ i, width (m i)) ≤ 3^D*(r*u) + (u+1)*(∑ i, c i) := by
  classical
  let S := Finset.univ.filter fun i => c i<r
  let f : S → (Fin D → Option Bool) := fun i j => (files i.1)[j.val]?
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    apply distinct
    exact padded D (short _ (Finset.mem_filter.mp i.2).2) (short _ (Finset.mem_filter.mp j.2).2) e
  have card : S.card ≤ 3^D := by
    simpa using Fintype.card_le_of_injective f inj
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=univ) (fun i _ => cost r u (m i) (c i) hr hu (mc i))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _

theorem explicit_bits (files : I → List Bool) (distinct : Function.Injective files)
    (m : I → ℕ) (len : ∀ i, (files i).length = descriptor (m i))
    (r u : ℕ) (hr : 0<r) (hu : r ≤ 2^u) :
    r * (∑ i, width (m i)) ≤ 3^r*(r*u) + (u+1)*(∑ i, (files i).length) := by
  exact packing files distinct m (fun i => (files i).length)
    (fun i => (desk _).trans_eq (len i).symm) r u r hr hu (fun _ h => h.le)

theorem explicit_states (files : I → List Bool) (distinct : Function.Injective files)
    (m : I → ℕ) (len : ∀ i, (files i).length = descriptor (m i))
    (r u : ℕ) (hr : 0<r) (hu : r ≤ 2^u) :
    r * (∑ i, width (m i)) ≤ 3^((2*r+1)*(1+u))*(r*u) + (u+1)*(∑ i, m i) := by
  apply packing files distinct m m (fun _ => le_rfl) r u _ hr hu
  intro i k
  rw [len,descriptor]
  apply Nat.mul_le_mul (by omega)
  exact Nat.add_le_add_left ((Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr (k.le.trans hu)) _

theorem radius (m : I → ℕ) :
    (∏ i, m i) ≤ 2 ^ (∑ i, width (m i)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_pow_clog (b:=2) (by decide) _)

end Addressed.Packing

/-! ### Parameters -/

namespace Addressed.Parameters

def address (q k : ℕ) (i : Fin k) : Address q := fun j => ((i.val / q ^ j.val : ℕ) : ZMod q)

theorem uniq_digits (q n i j : ℕ) (hi : i < q^n) (hj : j < q^n)
    (h : ∀ t<n, (i/q^t)%q=(j/q^t)%q) : i=j := by
  induction n generalizing i j with
  | zero => rw [pow_zero] at hi hj; omega
  | succ n ih =>
    rw [pow_succ] at hi hj
    have qpos : 0<q := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    have e0 := h 0 (Nat.zero_lt_succ _)
    simp only [pow_zero,Nat.div_one] at e0
    have e : i/q=j/q := by
      apply ih _ _ ((Nat.div_lt_iff_lt_mul qpos).mpr hi) ((Nat.div_lt_iff_lt_mul qpos).mpr hj)
      intro t ht
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_succ']
      exact h _ (Nat.succ_lt_succ ht)
    calc
      i = i%q + q*(i/q) := (Nat.mod_add_div i q).symm
      _ = j%q + q*(j/q) := by rw [e,e0]
      _ = j := Nat.mod_add_div j q

theorem effective (q k : ℕ) (hk : k ≤ q^q) : Function.Injective (address q k) := by
  intro i j eq
  apply Fin.ext
  apply uniq_digits q q _ _ (i.isLt.trans_le hk) (j.isLt.trans_le hk)
  intro t lt
  have e := congrArg ZMod.val (congrFun eq (t:ZMod q))
  simpa only [address,ZMod.val_natCast,ZMod.val_natCast_of_lt lt,Nat.mod_eq_of_lt lt] using e

def blocks (T h : ℕ) := (T-1)/h + 1

theorem packing (T h : ℕ) (ht : 0<T) (hh : 0<h) (small : h≤T) :
    blocks T h ≤ T ∧ T ≤ h * blocks T h ∧ h * blocks T h ≤ 2*T := by
  have a := Nat.div_le_self (T-1) h
  have b := Nat.div_add_mod (T-1) h
  have c := Nat.mod_lt (T-1) hh
  rw [blocks,Nat.mul_add,Nat.mul_one]
  omega

theorem capacity (T h r q : ℕ) (ht : 0<T) (hh : 0<h) (small : h≤T)
    (bits : T ≤ 2^r) (cover : r≤h*q) (base : q=2^h) :
    blocks T h ≤ q^q ∧ 2^T ≤ q^(blocks T h) := by
  obtain ⟨a,b,_⟩ := packing T h ht hh small
  have e : q^q = 2^(h*q) := by rw [pow_mul,base]
  rw [e]
  constructor
  · exact (a.trans bits).trans (Nat.pow_le_pow_right (by decide) cover)
  · rw [base,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) b

theorem efficient (h r : ℕ) (hr : 0<r) (hh : 0<h)
    (minimal : (h-1)*2^(h-1)<r) : h * 2^h ≤ 4*r := by
  obtain _|h := h
  · omega
  rw [Nat.succ_sub_one] at minimal
  by_cases h0 : h=0
  · subst h; simp; omega
  · have e : h+1 ≤ 2*h := by omega
    calc
      (h+1)*2^(h+1) ≤ (2*h) * 2^(h+1) := Nat.mul_le_mul_right _ e
      _ = 4*(h*2^h) := by rw [pow_succ]; ring
      _ ≤ 4*r := Nat.mul_le_mul_left _ minimal.le

def memoryStates (t q : ℕ) := (3*q+2)*t + 1

theorem memory (t q : ℕ) (pos : 0<q) : memoryStates t q ≤ (5*t+1)*q := by
  have h : 3*q+2 ≤ 5*q := by omega
  calc
    memoryStates t q ≤ 5*q*t + q := Nat.add_le_add (Nat.mul_le_mul_right _ h) pos
    _ = (5*t+1)*q := by ring

open Packing in
theorem file (t h q : ℕ) (pos : 0<h) (base : q=2^h) :
    descriptor (memoryStates t q) ≤
      (2*(5*t+1)+1)*(2+width (5*t+1))*(q*h) := by
  have qp : 0<q := by rw [base]; exact Nat.pow_pos (by decide)
  have a := memory t q qp
  have b : width (memoryStates t q) ≤ width (5*t+1)+h := by
    apply (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr
    rw [pow_add,←base]
    exact a.trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
  have d : 1 + width (memoryStates t q) ≤ (2+width (5*t+1))*h := by
    have l : width (5*t+1) ≤ width (5*t+1)*h :=
      (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ pos)
    rw [Nat.add_mul]
    omega
  rw [descriptor, Nat.mul_mul_mul_comm _ _ q h]
  exact Nat.mul_le_mul (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega) d

end Addressed.Parameters

#print axioms Addressed.run_append
#print axioms Addressed.run_cons
#print axioms Addressed.tag_count
#print axioms Addressed.address_count
#print axioms Addressed.run_dead
#print axioms Addressed.forward
#print axioms Addressed.reverse
#print axioms Addressed.one_temp
#print axioms Addressed.stay
#print axioms Addressed.one_skip
#print axioms Addressed.tour_skip
#print axioms Addressed.tour_temp
#print axioms Addressed.all_indices
#print axioms Addressed.tested
#print axioms Addressed.pass_result
#print axioms Addressed.rounds_result
#print axioms Addressed.select
#print axioms Addressed.lower
#print axioms Addressed.raiseValue
#print axioms Addressed.unchosen
#print axioms Addressed.chosen
#print axioms Addressed.update
#print axioms Addressed.good_packet
#print axioms Addressed.bad_packet
#print axioms Addressed.transcript
#print axioms Addressed.intersection
#print axioms Addressed.addressable
#print axioms Addressed.Controller.none_reject
#print axioms Addressed.Controller.snapshots
#print axioms Addressed.Controller.active
#print axioms Addressed.Controller.simulate
#print axioms Addressed.Controller.helper_count
#print axioms Addressed.Binary.sink
#print axioms Addressed.Binary.exact_simulation
#print axioms Addressed.Binary.read_ones
#print axioms Addressed.Binary.inverse
#print axioms Addressed.Binary.recover
#print axioms Addressed.Binary.compile
#print axioms Addressed.Binary.code_len
#print axioms Addressed.Binary.bin_count
#print axioms Addressed.Controller.ignore_silence
#print axioms Addressed.Controller.common_on_code
#print axioms Addressed.Controller.common_exact
#print axioms Addressed.Controller.binary_reduction
#print axioms Addressed.Controller.singleton
#print axioms Addressed.Machine.pack_modify
#print axioms Addressed.Machine.encode_trace
#print axioms Addressed.Machine.decode_trace
#print axioms Addressed.Machine.binary_machine
#print axioms Addressed.Machine.bits
#print axioms Addressed.Counter.fin_append
#print axioms Addressed.Counter.legal_append
#print axioms Addressed.Counter.peel
#print axioms Addressed.Counter.unique_loop
#print axioms Addressed.Counter.countdown
#print axioms Addressed.Counter.advanceLag
#print axioms Addressed.Counter.lag0
#print axioms Addressed.Counter.lagq
#print axioms Addressed.Counter.full_cycle
#print axioms Addressed.Counter.long_unique
#print axioms Addressed.Counter.stream_len
#print axioms Addressed.Counter.unique_binary
#print axioms Addressed.Count.start
#print axioms Addressed.Count.next_iff
#print axioms Addressed.Count.asc
#print axioms Addressed.Count.stable
#print axioms Addressed.Count.settled
#print axioms Addressed.Count.reach_bound
#print axioms Addressed.Count.all_forced
#print axioms Addressed.Count.forced_row
#print axioms Addressed.Count.forced_layer
#print axioms Addressed.Count.inductive_count
#print axioms Addressed.Count.rejection_exact
#print axioms Addressed.Product.path_word
#print axioms Addressed.Product.bounded
#print axioms Addressed.Product.coord
#print axioms Addressed.Product.product_bound
#print axioms Addressed.Packing.desk
#print axioms Addressed.Packing.expand
#print axioms Addressed.Packing.cost
#print axioms Addressed.Packing.padded
#print axioms Addressed.Packing.packing
#print axioms Addressed.Packing.explicit_bits
#print axioms Addressed.Packing.explicit_states
#print axioms Addressed.Packing.radius
#print axioms Addressed.Parameters.uniq_digits
#print axioms Addressed.Parameters.effective
#print axioms Addressed.Parameters.packing
#print axioms Addressed.Parameters.capacity
#print axioms Addressed.Parameters.efficient
#print axioms Addressed.Parameters.memory
#print axioms Addressed.Parameters.file
