# Proof audit and scope

This is an internal adversarial checklist. It is not an external review or a claim of priority.

## Statement and earlier bounds

- [M. Wehar, arXiv:2512.00297v2](https://arxiv.org/pdf/2512.00297v2) (23 March 2026), first page, defines the input cost in bits. In §4, Theorem 4 (PDF p. 5), the explicit-table argument excludes o(n/(log n log log n)) nondeterministic space. Remark 5 suggests grouping cells; Remark 6 (PDF p. 6) discusses a succinct description excluding o(n/log n). These are not interchangeable. The earlier ICALP 2014 paper is cited as background via Wehar's reference 31. The 2020 manuscript cited in Remark 6 was not used as a source of an explicit-table theorem.
- Our local descriptor for m states has length b(m) = (2m+1)(1+ceil(log₂ m)). Each state name is local to one table. No grammar compression of transition tables, shared lookup tables, or promise on candidate words is used. A format requiring a global name length across all factors could change the bit result. The state-sum theorem fixes a binary alphabet: an unbounded alphabet can implement a k-bit counter with just 3k states (paper §2).
- The bit exclusion here is o(n log log n / log n). Relative to the displayed exclusion in Theorem 4, the scale is larger by (log log n)². The deterministic time corollary uses [Williams, Theorem 1.1](https://arxiv.org/pdf/2502.17779#page=2), for every time function at least n on multitape machines. It gives no claim about a word RAM. Compare Wehar §5, Theorem 8 (PDF p. 6).
- Background on rejection by counting: [Immerman](https://doi.org/10.1137/0217058) and [Szelepcsényi](https://doi.org/10.1007/BF00299636). The paper gives a direct uniform rejection algorithm, not just an appeal to a possibly nonuniform choice of a smaller space class.
- Literature checks included preprints, public papers, repository names and code, including combinations of “DFA-INT”, “log log”, “Wehar”, “intersection non-emptiness”, “space lower bound” and “2512.00297”. Bibliography hits are not solutions. No same statement was identified in the checks. Searches are not an exhaustive priority guarantee.

## Decision argument under hostile readings

1. **The upper bound needs exact duplicates only.** For each descriptor in turn, rescan all earlier ones; compare lengths and bits. One retained vector and one step counter suffice. Equal languages with different numberings may both remain. Their descriptions still count separately against the small-file cap. A one-state table has zero-bit state fields; its acceptance mask must still be checked. Test the initial state before guessing.
2. **One hard language.** The self-delimiting machine description is followed by arbitrary padding. The simulated machine sees the entire string, including that padding. A single work head and binary work symbols are fixed in advance, and the state count is explicit unary. For input length s, configurations number a·(s+2)·s·2^s with a≤s. Enforce the work boundary by deleting out-of-range edges. Invalid codes are rejected. The work area of the universal simulator is O(s) uniformly, including the count and path length; the table remains on the input tape.
3. **Do not store the guessed reachability set.** To test one successor row, enumerate the candidates once, count the positives, certify each by a bounded path and retain one flag. Cardinal equality and inclusion force exactly the reachable set. Every true row admits a successful sequence of guesses. The finite-space loops can all be clocked. For the contradiction, any alleged sublinear decider can be normalized to a single zero-initialized binary work tape, with constant factor overhead and, if needed, logarithmic bookkeeping. It is this normalized machine whose description is padded. A branch bound eventually below s holds for *every* branch on that string.
4. **No missing input tape.** A fixed decider for the diagonal language is normalized to a fixed one-tape machine of length T=Cs. Its input bits and head markers are laid out in deterministic initial blocks. The output program controls only the source position and finite state. It cannot read the hypothetical source tape except by guesses checked by the bank. Choosing a transition is synchronized by one common instruction. The remaining padded cells in the last block are inaccessible to the simulated head.
5. **No syntax promise.** The helper checkers reject malformed controller traces and the binary parser rejects incomplete or overflowing code. Only the program may choose addresses; it uses a legal simulated head. The bank alone is not a recognizer of valid programs. Reading a wrong block permanently kills at least one factor. Conversely every accepting source computation can choose its true data and transitions.
6. **Input scales.** With r=ceil(log₂ T), choose the least positive h with h·2^h≥r. Put q=2^h and K=ceil(T/h). Then r≤hq≤4r, h=Θ(log r), q^q≥K, and hK≥T. The W=O(log s) auxiliary cells each require O(W) states; the program and instruction alphabets are fixed. For t instructions and p controls each binary register needs a=t(3q+2)+1 states and each helper c=t(2pW+1)+1. Compute N=Ka+Wc and n=Kb(a)+Wb(c) separately, not n=N·log N. Writing each field by its index and replaying any requested bit costs O(log s) additional work; the reduction is a sequential deterministic transducer, not a circuit supplied to the decider. It has no output tape read access.
7. **Lower-bound transfer is uniform.** Both output measures grow at least as K. Substitution of their upper bounds into the eventually increasing scales gives O(s). A purported little-o algorithm therefore gives o(s) space for the one diagonal language on all large lengths, including the O(log s) work for transducer replay. No length-by-length lower bound is asserted.
8. **Singletons are independent.** The only nondeterministic act of the counter program is a canonical guess of the old digit. The first false guess is rejected. The final accepting control has no outgoing instructions. No extra idle transitions or noncanonical binary spellings are permitted. Each complete stream determines its successive old digits: the drop ends each packet and the number of less letters before its guard specifies d. The high-to-low recursive schedule in Lean is equivalent to the iterative carry loop: before the highest digit is touched the lower digits must run until a carry out, and this subroutine repeats after each nonwrapping touch of the highest digit. Induct on the number of digits; the zero-digit subroutine emits nothing. The lower bound at *all budgets* uses a sufficiently small constant multiple of F(B) or G(B) as the source length.

## Formal boundary

Line numbers are for the included merged [Bank.lean](lean/Bank.lean).

| Paper | Lean anchor | Verified fact | Remaining interpretation |
| --- | --- | --- | --- |
| §2 | 1130–1178, 1191–1271 | Product path shortening; packing for distinct descriptors, both measures; vector width | Executing the rescans and asymptotic choices of r |
| §3 | 58, 81, 167, 243, 299, 352 | Exact state/address counts, address test, q rotations, update and stream legality | None for the packet formula |
| §4 | 475, 492, 535–628, 677, 693 | Synchronous local checkers, decoding, length and common language | Uniform construction of the finite program from pseudocode |
| §5 | 1053–1119 | Bounded reachability, forced enumeration and correct rejection criterion | Turing encoding, path certification, workspace accounting, diagonalization |
| §6 | 775–818, 1281–1362 | Legal packet sequences exactly simulate bit updates; computable address formula injective; block and cost inequalities | Program projection hypothesis, effective enumeration of table bits, asymptotic transfer |
| §7 | 710, 876, 945, 967, 1002 | Unique legal overflow trace, length and binary singleton under explicit program hypotheses | Construction and uniqueness of the printing program |

The controller interfaces `binary_machine` and `unique_binary` do **not** by themselves construct a universal verifier. The former assumes that the controller projects to precisely the packet streams of the syntactic source traces. The latter assumes the counter projection plus uniqueness of the emitting trace on successful streams. These are discharged by the loops in §§6–7, not by hidden axioms. The full machine-complexity assertions and Williams's external theorem are not claimed to be Lean theorems.

## Sample accounting and negative controls

The concrete implementation in §9 has p=28 controls and t=458 instructions. Its static layout takes W=q²+2q+2 cells. It searches the synchronized product at complete instruction boundaries, ignoring only immediate irreversible failures. Letter encoding is handled separately: count overflow goes to a permanent sink and any positive pending count rejects at end of input.

| q | K | W | Binary register states | Binary helper states | Total N | Total n bits | Unique word bits |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 10 | 3,665 | 256,939 | 2,584,050 | 98,018,222 | 390,486 |
| 3 | 4 | 17 | 5,039 | 436,475 | 7,440,231 | 297,367,764 | 3,327,489 |
| 4 | 3 | 26 | 6,413 | 667,307 | 17,369,221 | 729,238,524 | 4,291,782 |

Counts include unreachable states and the whole explicit binary syntax. At these small sizes the fixed overhead dominates. These tests are directional checks, not evidence by extrapolation. The `scales` function in check.py separately evaluates a hypothetical fixed bank multiplier t=13 to check elementary inequalities, not the controller sample size.

- The cell test checks all 4,214,116 choices of addresses, data and old/new values at q=1,2,3,4. Wrong reads at an addressed cell must go to the sink. A wrong read at a different address must have no effect.
- The reader test compares every labeled transition and every accepting set reachable backwards for 1,024 nondeterministic systems over four bits. It includes cyclic instances.
- The shell tests use self-delimited table concatenation, invalid fields and incomplete bit spellings. The finite graph counting test enumerates all 512 three-vertex directed graphs including loops, every start and every accepting mask.
- The product search computes reachable states, trims by reverse reachability, rejects cycles in the retained graph and counts all accepting paths. The surviving projection is compared with base-q arithmetic, not just with another simulation of the program.
