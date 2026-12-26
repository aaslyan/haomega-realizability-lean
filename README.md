# Modified realizability for HA^ω with transfinite induction

A Lean 4 formalization of Kreisel's modified realizability for HA^ω, Heyting arithmetic in
all finite types, extended by transfinite induction along an arbitrary decidable
well-founded order `≺` on `ℕ`.

## The system

- **Types** (`Ty`): `unit`, `nat`, arrows and products, interpreted set-theoretically
  (`Ty.interp`).
- **Terms** (`Tm Γ τ`): Gödel's System T, intrinsically typed with de Bruijn indices: the
  λ-calculus with products, numerals, primitive addition, the recursor `recNat` at every
  type, an order test `prec` and recursion `tiRec` along `≺`.
- **The order** (`TIOrder`): any decidable well-founded relation on `ℕ`. It is a parameter,
  and every theorem holds for every instance; a notation system for the ordinals below `ε₀`
  gives HA^ω + TI(ε₀).
- **Formulas** (`Formula Γ a`): indexed by the type `a` of their realizers, so substitution
  preserves the realizer type by construction and no casts appear anywhere.
- **Derivations** (`Deriv Δ φ`): natural deduction with 29 rules. They cover the
  intuitionistic connectives, induction on `ℕ`, transfinite induction along `≺`
  (`Deriv.ti`), Leibniz equality at every type, System T's computation rules, and
  decidability of equality on `ℕ`.
- **Realizability** (`MR φ e x`): Kreisel's modified realizability.
- **Compilation** (`hsOf`): a compiler from System T to an untyped λ-calculus with closures
  (`HsTm`), whose meaning is a big-step evaluation relation (`HsEval`).

## Results

All ten theorems are in `Challenge.lean` and are proved in the `HAomega` library.

| Theorem | Statement |
|---|---|
| `soundness_closed` | Every closed derivation has a realizer that is the value of a closed System T term. |
| `eval_continuous2` | Every closed term of type `(ℕ → ℕ) → ℕ` denotes a continuous functional. |
| `soundness_continuous2` | So a closed derivation whose realizers have type `(ℕ → ℕ) → ℕ` has a continuous realizer. |
| `not_decides_zero` | No closed term decides whether a function `ℕ → ℕ` is identically zero. |
| `zeroTest_interp` | `∀f. ∃n. (n = 0 → ∀k. f k = 0) ∧ ((∀k. f k = 0) → n = 0)` is true. |
| `zeroTest_not_derivable` | HA^ω + TI(≺) does not derive it. |
| `hsOf_correct` | The compiled program evaluates, and its value agrees with the source term's value at every type (`Rel`). |
| `hsOf_closed_nat` | A closed program of type `ℕ` evaluates to exactly the number its source denotes, and to nothing else. |
| `hsOf_closed_fun` | The same for a closed program of type `ℕ → ℕ` applied to a numeral. |
| `soundness_closed_hs` | Every closed derivation has a System T realizer whose compiled program computes it. |

Every theorem except `zeroTest_interp` uses only the axioms `propext` and `Quot.sound`.
`zeroTest_interp` also uses `Classical.choice`, because the formula is an instance of the
limited principle of omniscience.

## How the proofs go

- **Extraction** (`HAomega/Extraction.lean`) maps each derivation rule to a System T term
  former. Transfinite induction maps to `tiRec`.
- **Soundness** (`HAomega/Soundness.lean`) is an induction on the derivation. Its invariant
  says the realizer environment agrees with the object environment and realizes every
  hypothesis. The transfinite-induction case is a well-founded induction along `≺`.
- **Continuity** (`HAomega/Continuity.lean`) is a logical relation over an oracle
  `α : ℕ → ℕ`. `Tracked τ X` says the family `X` is continuous at base type and preserved
  by application at function type. Every term is tracked, by induction on the term. No
  associates are constructed.
- **The zero test** (`HAomega/Collapse.lean`) uses a modulus argument. At the zero
  sequence, any proposed modulus `m` is defeated by the sequence that is `1` at `m` and `0`
  elsewhere. A derivation of the zero test would have a closed realizer whose first
  component decides it.
- **Compilation** (`HAomega/Compilation.lean`) erases types, so its correctness is a
  logical relation `Rel τ x v` rather than an equation: equality at `ℕ`, and at function
  types, application of the target value to related arguments gives related results.
  The proof is an induction on the term; the `tiRec` case is a well-founded induction
  along `≺`. The target's order test and recursion guard are interpreted by the decision
  procedure of `≺`. Target evaluation is deterministic (`HsEval.det`), which gives the
  uniqueness half of `hsOf_closed_nat`. Printing the target as the source text of a real
  language, and that language's implementation, are outside the theorems.

## Origin

This is the core of a larger development,
[modified-realizability-haomega](https://github.com/aaslyan/modified-realizability-haomega).
That development fixes `≺` to an ε₀ notation system, and adds ordinal notations, hydras,
rationals and dyadics as primitive types, with case studies built on them. Here those
primitives are removed, and `≺` is a parameter.

## Building

```
lake exe cache get
lake build
```

Lean and Mathlib v4.36.0. `scripts/verify-comparator.sh` runs Comparator on
`Challenge.lean` against `Solution.lean` with the Lean, nanoda and con-ron kernels.
