/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Modified realizability for HA^ω + TI(≺): advertised statements

HA^ω is Heyting arithmetic in all finite types. Its terms are those of Gödel's System T
(`Tm`), and its formulas (`Formula Γ a`) are indexed by the type `a` of their
realizers. The proof system `Deriv` adds to the intuitionistic connectives and induction
on `ℕ` a rule of transfinite induction along an order `≺` on `ℕ` (`Deriv.ti`), and the
term language has the matching recursor `tiRec`. The order is a parameter: any decidable
well-founded relation (`TIOrder`), for instance a notation system for the ordinals
below `ε₀`. Every statement below holds for every such order.

* **Soundness** (`soundness_closed`): every closed derivation has a modified realizer
  (`MR`, Kreisel 1959) that is the value of a closed System T term.
* **Continuity** (`eval_continuous2`): every closed System T term of type `(ℕ → ℕ) → ℕ`
  denotes a continuous functional (`Continuous2`); so closed derivations of formulas
  with realizers of that type have continuous realizers (`soundness_continuous2`).
* **The zero test**: no closed term decides whether a function `ℕ → ℕ` is identically
  zero (`not_decides_zero`), so HA^ω + TI(≺) does not derive
  `∀f. ∃n. (n = 0 → ∀k. f k = 0) ∧ ((∀k. f k = 0) → n = 0)` (`zeroTest_not_derivable`),
  although it is true (`zeroTest_interp`).
* **Compilation** (`hsOf_correct`): the compiler `hsOf` from System T to an untyped
  target language with a big-step semantics (`HsEval`) is correct: in related
  environments the compiled program evaluates to a value related (`Rel`) to the
  source term's value, at every type. A closed program of type `ℕ` evaluates to exactly
  the number its source denotes, and to nothing else (`hsOf_closed_nat`, and
  `hsOf_closed_fun` at type `ℕ → ℕ`); so every closed derivation's realizer is computed
  by a compiled program (`soundness_closed_hs`).
-/

-- `TIOrder` has no parameters on purpose: every theorem holds for an arbitrary
-- order, so it is assumed locally, never declared as a global instance.
set_option linter.concreteInstances false

@[expose] public section

namespace HAomega

/-! ## Finite types -/

/-- The finite types: `unit`, `nat`, function types and product types. -/
inductive Ty where
  | unit : Ty
  | nat : Ty
  | arrow : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- The set-theoretic interpretation of a finite type. -/
@[reducible] def Ty.interp : Ty → Type
  | .unit => Unit
  | .nat => ℕ
  | .arrow a b => a.interp → b.interp
  | .prod a b => a.interp × b.interp

/-- A canonical value at every finite type. `tiRec` returns it when a recursive call
is not below the current argument. -/
def Ty.dfltVal : (τ : Ty) → τ.interp
  | .unit => ()
  | .nat => 0
  | .arrow _ b => fun _ ↦ b.dfltVal
  | .prod a b => (a.dfltVal, b.dfltVal)

/-! ## System T -/

/-- A de Bruijn index carrying its type: a position in `Γ` holding a `τ`. -/
inductive Var : List Ty → Ty → Type where
  | here {Γ : List Ty} {τ : Ty} : Var (τ :: Γ) τ
  | there {Γ : List Ty} {τ σ : Ty} : Var Γ τ → Var (σ :: Γ) τ

/-- Terms of System T in context `Γ` of type `τ`. Beyond the simply typed
λ-calculus with products and the numerals: primitive addition, the recursor `recNat`
at every type, the order test `prec a b` (`1` if `a ≺ b`, else `0`), and `tiRec`,
recursion along `≺` whose step receives, at `x`, the recursive values at every `y`
together with a (contentless) witness of `y ≺ x`. -/
inductive Tm : List Ty → Ty → Type where
  | var {Γ : List Ty} {τ : Ty} : Var Γ τ → Tm Γ τ
  | lam {Γ : List Ty} {a b : Ty} : Tm (a :: Γ) b → Tm Γ (.arrow a b)
  | app {Γ : List Ty} {a b : Ty} : Tm Γ (.arrow a b) → Tm Γ a → Tm Γ b
  | star {Γ : List Ty} : Tm Γ .unit
  | pair {Γ : List Ty} {a b : Ty} : Tm Γ a → Tm Γ b → Tm Γ (.prod a b)
  | fst {Γ : List Ty} {a b : Ty} : Tm Γ (.prod a b) → Tm Γ a
  | snd {Γ : List Ty} {a b : Ty} : Tm Γ (.prod a b) → Tm Γ b
  | zero {Γ : List Ty} : Tm Γ .nat
  | succ {Γ : List Ty} : Tm Γ .nat → Tm Γ .nat
  | add {Γ : List Ty} : Tm Γ .nat → Tm Γ .nat → Tm Γ .nat
  | recNat {Γ : List Ty} {τ : Ty} :
      Tm Γ τ → Tm Γ (.arrow .nat (.arrow τ τ)) → Tm Γ .nat → Tm Γ τ
  | prec {Γ : List Ty} : Tm Γ .nat → Tm Γ .nat → Tm Γ .nat
  | tiRec {Γ : List Ty} {τ : Ty} :
      Tm Γ (.arrow .nat (.arrow (.arrow .nat (.arrow .unit τ)) τ)) →
      Tm Γ .nat → Tm Γ τ

/-- A type-preserving renaming of variables. -/
def Ren (Γ Δ : List Ty) : Type := (τ : Ty) → Var Γ τ → Var Δ τ

/-- Weakening: every variable of `Γ` is a variable of `σ :: Γ`. -/
def Ren.wk {Γ : List Ty} (σ : Ty) : Ren Γ (σ :: Γ) := fun _ v ↦ .there v

/-- Push a renaming under a binder. -/
def Ren.ext {Γ Δ : List Ty} {σ : Ty} (ρ : Ren Γ Δ) : Ren (σ :: Γ) (σ :: Δ)
  | _, .here => .here
  | _, .there v => .there (ρ _ v)

/-- Apply a renaming to a term. -/
def Tm.rename {Γ Δ : List Ty} (ρ : Ren Γ Δ) : {τ : Ty} → Tm Γ τ → Tm Δ τ
  | _, .var v => .var (ρ _ v)
  | _, .lam t => .lam (t.rename ρ.ext)
  | _, .app f a => .app (f.rename ρ) (a.rename ρ)
  | _, .star => .star
  | _, .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | _, .fst t => .fst (t.rename ρ)
  | _, .snd t => .snd (t.rename ρ)
  | _, .zero => .zero
  | _, .succ t => .succ (t.rename ρ)
  | _, .add a b => .add (a.rename ρ) (b.rename ρ)
  | _, .recNat z s n => .recNat (z.rename ρ) (s.rename ρ) (n.rename ρ)
  | _, .prec a b => .prec (a.rename ρ) (b.rename ρ)
  | _, .tiRec s n => .tiRec (s.rename ρ) (n.rename ρ)

/-- A type-preserving substitution of terms for variables. -/
def Sub (Γ Δ : List Ty) : Type := (τ : Ty) → Var Γ τ → Tm Δ τ

/-- Push a substitution under a binder. -/
def Sub.ext {Γ Δ : List Ty} {σ : Ty} (s : Sub Γ Δ) : Sub (σ :: Γ) (σ :: Δ)
  | _, .here => .var .here
  | _, .there v => (s _ v).rename (Ren.wk σ)

/-- Apply a substitution to a term. -/
def Tm.subst {Γ Δ : List Ty} (s : Sub Γ Δ) : {τ : Ty} → Tm Γ τ → Tm Δ τ
  | _, .var v => s _ v
  | _, .lam t => .lam (t.subst s.ext)
  | _, .app f a => .app (f.subst s) (a.subst s)
  | _, .star => .star
  | _, .pair a b => .pair (a.subst s) (b.subst s)
  | _, .fst t => .fst (t.subst s)
  | _, .snd t => .snd (t.subst s)
  | _, .zero => .zero
  | _, .succ t => .succ (t.subst s)
  | _, .add a b => .add (a.subst s) (b.subst s)
  | _, .recNat z sc n => .recNat (z.subst s) (sc.subst s) (n.subst s)
  | _, .prec a b => .prec (a.subst s) (b.subst s)
  | _, .tiRec sc n => .tiRec (sc.subst s) (n.subst s)

/-- Weaken a term into a context with one more variable. -/
def Tm.wk {Γ : List Ty} {τ σ : Ty} (t : Tm Γ τ) : Tm (σ :: Γ) τ :=
  t.rename (Ren.wk σ)

/-- The substitution `here ↦ u`, `there v ↦ v`. -/
def Sub.one {Γ : List Ty} {a : Ty} (u : Tm Γ a) : Sub (a :: Γ) Γ
  | _, .here => u
  | _, .there v => .var v

/-- Substitute a term for the outermost variable. -/
def Tm.subst1 {Γ : List Ty} {a τ : Ty} (t : Tm (a :: Γ) τ) (u : Tm Γ a) : Tm Γ τ :=
  t.subst (Sub.one u)

/-! ## The order of transfinite induction -/

/-- **The order `≺` of transfinite induction**: any decidable well-founded relation
on `ℕ`. Every statement is made for an arbitrary instance. -/
class TIOrder where
  /-- The order `≺`. -/
  lt : ℕ → ℕ → Prop
  /-- `≺` is decidable. -/
  decLt : DecidableRel lt
  /-- `≺` is well-founded. -/
  wf : WellFounded lt

instance TIOrder.instDecidableLt [TIOrder] (a b : ℕ) : Decidable (TIOrder.lt a b) :=
  TIOrder.decLt a b

/-- `ℕ`, wrapped so that `≺`, not `<`, is the well-founded relation used for `tiRecVal`. -/
structure TIOrder.Code where
  /-- The wrapped number. -/
  code : ℕ

instance TIOrder.Code.instWellFoundedRelation [TIOrder] : WellFoundedRelation TIOrder.Code :=
  ⟨InvImage TIOrder.lt TIOrder.Code.code, InvImage.wf TIOrder.Code.code TIOrder.wf⟩

/-- Recursion along `≺`, the value of `tiRec`: at `x` the step is given, for every `y`,
the recursive value at `y` if `y ≺ x` and the canonical value otherwise. -/
def tiRecVal [TIOrder] {τ : Ty} (step : ℕ → (ℕ → Unit → τ.interp) → τ.interp)
    (x : ℕ) : τ.interp :=
  step x fun y _ ↦ if _h : TIOrder.lt y x then tiRecVal step y else τ.dfltVal
termination_by TIOrder.Code.mk x
decreasing_by exact _h

/-! ## Evaluation -/

/-- An environment: a value for every variable in scope. -/
def Env (Γ : List Ty) : Type := (τ : Ty) → Var Γ τ → τ.interp

/-- The empty environment. -/
def Env.nil : Env [] := fun _ v ↦ nomatch v

/-- Extend an environment with a value for the outermost variable. -/
def Env.cons {Γ : List Ty} {σ : Ty} (x : σ.interp) (e : Env Γ) : Env (σ :: Γ)
  | _, .here => x
  | _, .there v => e _ v

/-- Evaluation of a term in an environment. -/
def Tm.eval [TIOrder] {Γ : List Ty} : {τ : Ty} → Tm Γ τ → Env Γ → τ.interp
  | _, .var v, e => e _ v
  | _, .lam t, e => fun x ↦ t.eval (Env.cons x e)
  | _, .app f a, e => (f.eval e) (a.eval e)
  | _, .star, _ => ()
  | _, .pair a b, e => (a.eval e, b.eval e)
  | _, .fst t, e => (t.eval e).1
  | _, .snd t, e => (t.eval e).2
  | _, .zero, _ => 0
  | _, .succ t, e => (t.eval e) + 1
  | _, .add a b, e => a.eval e + b.eval e
  | _, .recNat z s n, e =>
      Nat.rec (motive := fun _ ↦ _) (z.eval e) (fun k ih ↦ s.eval e k ih) (n.eval e)
  | _, .prec a b, e => if TIOrder.lt (a.eval e) (b.eval e) then 1 else 0
  | _, .tiRec s n, e => tiRecVal (s.eval e) (n.eval e)

/-! ## Formulas -/

/-- Formulas of HA^ω in context `Γ`, indexed by the type of their realizers: `∧` and
`∃` pair, `∨` pairs a tag with both components, `→` and `∀` abstract, and equations
(at any type) and `⊥` are contentless. -/
inductive Formula : List Ty → Ty → Type where
  | bot {Γ : List Ty} : Formula Γ .unit
  | eq {Γ : List Ty} {τ : Ty} : Tm Γ τ → Tm Γ τ → Formula Γ .unit
  | and {Γ : List Ty} {a b : Ty} : Formula Γ a → Formula Γ b → Formula Γ (.prod a b)
  | or {Γ : List Ty} {a b : Ty} :
      Formula Γ a → Formula Γ b → Formula Γ (.prod .nat (.prod a b))
  | imp {Γ : List Ty} {a b : Ty} : Formula Γ a → Formula Γ b → Formula Γ (.arrow a b)
  | all {Γ : List Ty} {a : Ty} (τ : Ty) : Formula (τ :: Γ) a → Formula Γ (.arrow τ a)
  | ex {Γ : List Ty} {a : Ty} (τ : Ty) : Formula (τ :: Γ) a → Formula Γ (.prod τ a)

/-- Negation. -/
def Formula.neg {Γ : List Ty} {a : Ty} (φ : Formula Γ a) : Formula Γ (.arrow a .unit) :=
  φ.imp .bot

/-- Apply a renaming to a formula. -/
def Formula.rename {Γ Δ : List Ty} (ρ : Ren Γ Δ) : {a : Ty} → Formula Γ a → Formula Δ a
  | _, .bot => .bot
  | _, .eq s t => .eq (s.rename ρ) (t.rename ρ)
  | _, .and x y => .and (x.rename ρ) (y.rename ρ)
  | _, .or x y => .or (x.rename ρ) (y.rename ρ)
  | _, .imp x y => .imp (x.rename ρ) (y.rename ρ)
  | _, .all τ x => .all τ (x.rename ρ.ext)
  | _, .ex τ x => .ex τ (x.rename ρ.ext)

/-- Weaken a formula into a context with one more variable. -/
def Formula.wk {Γ : List Ty} {σ a : Ty} (φ : Formula Γ a) : Formula (σ :: Γ) a :=
  φ.rename (Ren.wk σ)

/-- Apply a substitution to a formula. -/
def Formula.subst {Γ Δ : List Ty} (s : Sub Γ Δ) : {a : Ty} → Formula Γ a → Formula Δ a
  | _, .bot => .bot
  | _, .eq x y => .eq (x.subst s) (y.subst s)
  | _, .and x y => .and (x.subst s) (y.subst s)
  | _, .or x y => .or (x.subst s) (y.subst s)
  | _, .imp x y => .imp (x.subst s) (y.subst s)
  | _, .all τ x => .all τ (x.subst s.ext)
  | _, .ex τ x => .ex τ (x.subst s.ext)

/-- Substitute a term for the outermost variable of a formula. -/
def Formula.subst1 {Γ : List Ty} {c a : Ty} (φ : Formula (c :: Γ) a) (u : Tm Γ c) :
    Formula Γ a :=
  φ.subst (Sub.one u)

/-- `φ(x)` re-pointed at the inner of two `ℕ` binders, `φ(y)` inside `∀x. ∀y. …`. -/
def Formula.atInner {Γ : List Ty} {a : Ty} (φ : Formula (.nat :: Γ) a) :
    Formula (.nat :: .nat :: Γ) a :=
  φ.rename (Ren.wk .nat).ext

/-- The substitution `x ↦ succ x` on the outermost variable. -/
def Sub.succHere {Γ : List Ty} : Sub (.nat :: Γ) (.nat :: Γ)
  | _, .here => .succ (.var .here)
  | _, .there v => .var (.there v)

/-- Truth of a formula in the set-theoretic model, in an environment. -/
def Formula.interp [TIOrder] : {Γ : List Ty} → {a : Ty} → Formula Γ a → Env Γ → Prop
  | _, _, .bot, _ => False
  | _, _, .eq s t, e => s.eval e = t.eval e
  | _, _, .and x y, e => x.interp e ∧ y.interp e
  | _, _, .or x y, e => x.interp e ∨ y.interp e
  | _, _, .imp x y, e => x.interp e → y.interp e
  | _, _, .all τ x, e => ∀ v : τ.interp, x.interp (Env.cons v e)
  | _, _, .ex τ x, e => ∃ v : τ.interp, x.interp (Env.cons v e)

/-! ## Derivations -/

/-- A list of hypotheses, indexed by the list of their realizer types. -/
inductive Ctx (Γ : List Ty) : List Ty → Type where
  | nil : Ctx Γ []
  | cons {a : Ty} {as : List Ty} : Formula Γ a → Ctx Γ as → Ctx Γ (a :: as)

/-- Weaken every hypothesis into a context with one more variable. -/
def Ctx.wk {Γ : List Ty} {σ : Ty} : {as : List Ty} → Ctx Γ as → Ctx (σ :: Γ) as
  | _, .nil => .nil
  | _, .cons φ Δ => .cons φ.wk Δ.wk

/-- **Natural deduction for HA^ω + TI(≺)**: `Deriv Δ φ` is a derivation of `φ` from
the hypotheses `Δ`. -/
inductive Deriv : {Γ : List Ty} → {as : List Ty} → Ctx Γ as →
    {a : Ty} → Formula Γ a → Type where
  | ax {Γ as a} {φ : Formula Γ a} {Δ : Ctx Γ as} : Deriv (.cons φ Δ) φ
  | wk {Γ as a b} {φ : Formula Γ a} {ψ : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ φ → Deriv (.cons ψ Δ) φ
  | andI {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ x → Deriv Δ y → Deriv Δ (.and x y)
  | andE₁ {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ (.and x y) → Deriv Δ x
  | andE₂ {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ (.and x y) → Deriv Δ y
  | orI₁ {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ x → Deriv Δ (.or x y)
  | orI₂ {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ y → Deriv Δ (.or x y)
  | orE {Γ as a b c} {x : Formula Γ a} {y : Formula Γ b} {z : Formula Γ c}
      {Δ : Ctx Γ as} :
      Deriv Δ (.or x y) → Deriv (.cons x Δ) z → Deriv (.cons y Δ) z → Deriv Δ z
  | impI {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv (.cons x Δ) y → Deriv Δ (.imp x y)
  | impE {Γ as a b} {x : Formula Γ a} {y : Formula Γ b} {Δ : Ctx Γ as} :
      Deriv Δ (.imp x y) → Deriv Δ x → Deriv Δ y
  | botE {Γ as a} {φ : Formula Γ a} {Δ : Ctx Γ as} :
      Deriv Δ (Formula.bot (Γ := Γ)) → Deriv Δ φ
  | allI {Γ as a} {τ : Ty} {φ : Formula (τ :: Γ) a} {Δ : Ctx Γ as} :
      Deriv Δ.wk φ → Deriv Δ (.all τ φ)
  | allE {Γ as a} {τ : Ty} {φ : Formula (τ :: Γ) a} {Δ : Ctx Γ as}
      (u : Tm Γ τ) : Deriv Δ (.all τ φ) → Deriv Δ (φ.subst1 u)
  | exI {Γ as a} {τ : Ty} {φ : Formula (τ :: Γ) a} {Δ : Ctx Γ as}
      (u : Tm Γ τ) : Deriv Δ (φ.subst1 u) → Deriv Δ (.ex τ φ)
  | exE {Γ as a b} {τ : Ty} {φ : Formula (τ :: Γ) a} {ψ : Formula Γ b}
      {Δ : Ctx Γ as} :
      Deriv Δ (.ex τ φ) → Deriv (.cons φ Δ.wk) ψ.wk → Deriv Δ ψ
  /-- Induction on `ℕ`. -/
  | ind {Γ as a} {φ : Formula (.nat :: Γ) a} {Δ : Ctx Γ as} :
      Deriv Δ (φ.subst1 .zero) →
      Deriv Δ (.all .nat (.imp φ (φ.subst Sub.succHere))) →
      Deriv Δ (.all .nat φ)
  /-- Transfinite induction along `≺`: from `∀x. (∀y. prec y x = 1 → φ(y)) → φ(x)`
  infer `∀x. φ(x)`. -/
  | ti {Γ as a} {φ : Formula (.nat :: Γ) a} {Δ : Ctx Γ as} :
      Deriv Δ (.all .nat (.imp
        (.all .nat (.imp
          (.eq (.prec (.var .here) (.var (.there .here))) (.succ .zero))
          φ.atInner))
        φ)) →
      Deriv Δ (.all .nat φ)
  | eqRefl {Γ as} {Δ : Ctx Γ as} {τ : Ty} (t : Tm Γ τ) : Deriv Δ (.eq t t)
  /-- Leibniz's rule, at every type. -/
  | eqSubst {Γ as a c} {Δ : Ctx Γ as} {s t : Tm Γ c} (φ : Formula (c :: Γ) a) :
      Deriv Δ (.eq s t) → Deriv Δ (φ.subst1 s) → Deriv Δ (φ.subst1 t)
  | convBeta {Γ as} {Δ : Ctx Γ as} {c d : Ty} (b : Tm (c :: Γ) d) (u : Tm Γ c) :
      Deriv Δ (.eq (.app (.lam b) u) (b.subst1 u))
  | convRecZero {Γ as} {Δ : Ctx Γ as} {τ : Ty} (z : Tm Γ τ)
      (s : Tm Γ (.arrow .nat (.arrow τ τ))) :
      Deriv Δ (.eq (.recNat z s .zero) z)
  | convRecSucc {Γ as} {Δ : Ctx Γ as} {τ : Ty} (z : Tm Γ τ)
      (s : Tm Γ (.arrow .nat (.arrow τ τ))) (n : Tm Γ .nat) :
      Deriv Δ (.eq (.recNat z s (.succ n)) (.app (.app s n) (.recNat z s n)))
  | convAddZero {Γ as} {Δ : Ctx Γ as} (x : Tm Γ .nat) :
      Deriv Δ (.eq (.add x .zero) x)
  | convAddSucc {Γ as} {Δ : Ctx Γ as} (x y : Tm Γ .nat) :
      Deriv Δ (.eq (.add x (.succ y)) (.succ (.add x y)))
  | convFst {Γ as} {Δ : Ctx Γ as} {c d : Ty} (x : Tm Γ c) (y : Tm Γ d) :
      Deriv Δ (.eq (.fst (.pair x y)) x)
  | convSnd {Γ as} {Δ : Ctx Γ as} {c d : Ty} (x : Tm Γ c) (y : Tm Γ d) :
      Deriv Δ (.eq (.snd (.pair x y)) y)
  | succNeZero {Γ as} {Δ : Ctx Γ as} (t : Tm Γ .nat) :
      Deriv Δ (Formula.eq (.succ t) .zero).neg
  | succInj {Γ as} {Δ : Ctx Γ as} (s t : Tm Γ .nat) :
      Deriv Δ ((Formula.eq (.succ s) (.succ t)).imp (.eq s t))
  /-- Decidability of equality on `ℕ`. -/
  | eqDec {Γ as} {Δ : Ctx Γ as} (s t : Tm Γ .nat) :
      Deriv Δ ((Formula.eq s t).or (Formula.eq s t).neg)

/-! ## Modified realizability -/

/-- **Modified realizability**: `MR φ e x` says that `x` realizes `φ` in the
environment `e`. A realizer of `x ∨ y` is a tag, `0` for the left disjunct, together
with candidates for both. -/
def MR [TIOrder] : {Γ : List Ty} → {a : Ty} → Formula Γ a → Env Γ → a.interp → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq s t, e, _ => s.eval e = t.eval e
  | _, _, .and x y, e, p => MR x e p.1 ∧ MR y e p.2
  | _, _, .or x y, e, p => (p.1 = 0 → MR x e p.2.1) ∧ (p.1 ≠ 0 → MR y e p.2.2)
  | _, _, .imp x y, e, f => ∀ z, MR x e z → MR y e (f z)
  | _, _, .all _ x, e, f => ∀ v, MR x (Env.cons v e) (f v)
  | _, _, .ex _ x, e, p => MR x (Env.cons p.1 e) p.2

/-! ## Continuity, and the zero test -/

/-- Continuity of a type-2 functional: at every `α`, the value depends only on a
finite initial segment of `α`. -/
def Continuous2 (F : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ α : ℕ → ℕ, ∃ n : ℕ, ∀ β : ℕ → ℕ, (∀ i < n, α i = β i) → F α = F β

/-- `∀k. f k = 0`, with `f` the variable two binders out (`∀f. ∃n. …`). -/
def allZero : Formula [.nat, .arrow .nat .nat] (.arrow .nat .unit) :=
  .all .nat (.eq (.app (.var (.there (.there .here))) (.var .here)) .zero)

/-- **The zero test**: `∀f. ∃n. (n = 0 → ∀k. f k = 0) ∧ ((∀k. f k = 0) → n = 0)`,
for `f : ℕ → ℕ`. Classically true, and an instance of the limited principle of
omniscience. -/
def zeroTest : Formula [] (.arrow (.arrow .nat .nat) (.prod .nat
    (.prod (.arrow .unit (.arrow .nat .unit)) (.arrow (.arrow .nat .unit) .unit)))) :=
  .all (.arrow .nat .nat) (.ex .nat
    (.and (.imp (.eq (.var .here) .zero) allZero) (.imp allZero (.eq (.var .here) .zero))))

/-! ## The untyped target language -/

/-- The position of a variable in its context, as a numeric de Bruijn index. -/
def Var.idx : {Γ : List Ty} → {τ : Ty} → Var Γ τ → ℕ
  | _, _, .here => 0
  | _, _, .there v => v.idx + 1

/-- The target of compilation: an untyped λ-calculus with numeric de Bruijn indices,
the unit value, pairs, numerals, addition, a numeric recursor, the order test, and
recursion along `≺`. `tiRec s n d` carries `d`, the translation of the canonical value
`Ty.dfltVal`, since an untyped program cannot rebuild a type-indexed default.
`recFun s d x` is the guarded recursive caller that `tiRec` hands to its step; it is an
internal form, not the image of any source term. -/
inductive HsTm where
  | var : ℕ → HsTm
  | lam : HsTm → HsTm
  | app : HsTm → HsTm → HsTm
  | unit : HsTm
  | pair : HsTm → HsTm → HsTm
  | fst : HsTm → HsTm
  | snd : HsTm → HsTm
  | lit : ℕ → HsTm
  | succ : HsTm → HsTm
  | add : HsTm → HsTm → HsTm
  | natRec : HsTm → HsTm → HsTm → HsTm
  | prec : HsTm → HsTm → HsTm
  | tiRec : HsTm → HsTm → HsTm → HsTm
  | recFun : HsTm → HsTm → ℕ → HsTm

/-- Values of the target. Functions are closures (code and environment). `caller s d ρ x`
is the guarded caller of the recursion at `x`, awaiting an index `y`; `caller2 s d ρ x y`
has received it and awaits the (contentless) witness of `y ≺ x`. -/
inductive HsVal where
  | nat : ℕ → HsVal
  | unit : HsVal
  | pair : HsVal → HsVal → HsVal
  | clos : HsTm → List HsVal → HsVal
  | caller : HsTm → HsTm → List HsVal → ℕ → HsVal
  | caller2 : HsTm → HsTm → List HsVal → ℕ → ℕ → HsVal

/-- **Big-step evaluation of the target**, in an environment of values indexed by
position. Call by value. The only primitive operation beyond arithmetic is the order
test, interpreted by the decision procedure of `≺`. The guarded caller recurses when
the order test succeeds and returns the carried default when it fails. -/
inductive HsEval [TIOrder] : HsTm → List HsVal → HsVal → Prop where
  | var {i : ℕ} {ρ : List HsVal} {v : HsVal} :
      ρ[i]? = some v → HsEval (.var i) ρ v
  | lam {b : HsTm} {ρ : List HsVal} : HsEval (.lam b) ρ (.clos b ρ)
  | app {f a b : HsTm} {ρ ρ' : List HsVal} {w v : HsVal} :
      HsEval f ρ (.clos b ρ') → HsEval a ρ w → HsEval b (w :: ρ') v →
      HsEval (.app f a) ρ v
  | unit {ρ : List HsVal} : HsEval .unit ρ .unit
  | pair {a b : HsTm} {ρ : List HsVal} {x y : HsVal} :
      HsEval a ρ x → HsEval b ρ y → HsEval (.pair a b) ρ (.pair x y)
  | fst {t : HsTm} {ρ : List HsVal} {x y : HsVal} :
      HsEval t ρ (.pair x y) → HsEval (.fst t) ρ x
  | snd {t : HsTm} {ρ : List HsVal} {x y : HsVal} :
      HsEval t ρ (.pair x y) → HsEval (.snd t) ρ y
  | lit {n : ℕ} {ρ : List HsVal} : HsEval (.lit n) ρ (.nat n)
  | succ {t : HsTm} {ρ : List HsVal} {n : ℕ} :
      HsEval t ρ (.nat n) → HsEval (.succ t) ρ (.nat (n + 1))
  | add {a b : HsTm} {ρ : List HsVal} {x y : ℕ} :
      HsEval a ρ (.nat x) → HsEval b ρ (.nat y) → HsEval (.add a b) ρ (.nat (x + y))
  | recZero {z s n : HsTm} {ρ : List HsVal} {v : HsVal} :
      HsEval n ρ (.nat 0) → HsEval z ρ v → HsEval (.natRec z s n) ρ v
  | recSucc {z s n : HsTm} {ρ : List HsVal} {k : ℕ} {v : HsVal} :
      HsEval n ρ (.nat (k + 1)) →
      HsEval (.app (.app s (.lit k)) (.natRec z s (.lit k))) ρ v →
      HsEval (.natRec z s n) ρ v
  | prec {a b : HsTm} {ρ : List HsVal} {x y : ℕ} :
      HsEval a ρ (.nat x) → HsEval b ρ (.nat y) →
      HsEval (.prec a b) ρ (.nat (if TIOrder.lt x y then 1 else 0))
  | tiRec {s n d : HsTm} {ρ : List HsVal} {x : ℕ} {v : HsVal} :
      HsEval n ρ (.nat x) →
      HsEval (.app (.app s (.lit x)) (.recFun s d x)) ρ v →
      HsEval (.tiRec s n d) ρ v
  | recFun {s d : HsTm} {x : ℕ} {ρ : List HsVal} :
      HsEval (.recFun s d x) ρ (.caller s d ρ x)
  | appRec {f a s d : HsTm} {ρ ρ' : List HsVal} {x y : ℕ} :
      HsEval f ρ (.caller s d ρ' x) → HsEval a ρ (.nat y) →
      HsEval (.app f a) ρ (.caller2 s d ρ' x y)
  | appRec2 {f a s d : HsTm} {ρ ρ' : List HsVal} {x y : ℕ} {w r : HsVal} :
      HsEval f ρ (.caller2 s d ρ' x y) → HsEval a ρ w → TIOrder.lt y x →
      HsEval (.tiRec s (.lit y) d) ρ' r → HsEval (.app f a) ρ r
  | appRec2Dflt {f a s d : HsTm} {ρ ρ' : List HsVal} {x y : ℕ} {w r : HsVal} :
      HsEval f ρ (.caller2 s d ρ' x y) → HsEval a ρ w → ¬ TIOrder.lt y x →
      HsEval d ρ' r → HsEval (.app f a) ρ r

/-- Application of a target value to a target value, with result `r`: a closure call,
or one step of the guarded caller. -/
def HsApp [TIOrder] (v w r : HsVal) : Prop :=
  (∃ (b : HsTm) (ρ : List HsVal), v = .clos b ρ ∧ HsEval b (w :: ρ) r)
  ∨ (∃ (s d : HsTm) (ρ : List HsVal) (x y : ℕ),
      v = .caller s d ρ x ∧ w = .nat y ∧ r = .caller2 s d ρ x y)
  ∨ (∃ (s d : HsTm) (ρ : List HsVal) (x y : ℕ), v = .caller2 s d ρ x y ∧
      ((TIOrder.lt y x ∧ HsEval (.tiRec s (.lit y) d) ρ r)
        ∨ (¬ TIOrder.lt y x ∧ HsEval d ρ r)))

/-- The target program for the canonical value `Ty.dfltVal τ`. -/
def hsDflt : Ty → HsTm
  | .unit => .unit
  | .nat => .lit 0
  | .arrow _ b => .lam (hsDflt b)
  | .prod a b => .pair (hsDflt a) (hsDflt b)

/-- **The compiler**: types are erased, typed variables become numeric indices, and
every term former becomes the target former of the same name. -/
def hsOf : {Γ : List Ty} → {τ : Ty} → Tm Γ τ → HsTm
  | _, _, .var v => .var v.idx
  | _, _, .lam t => .lam (hsOf t)
  | _, _, .app f a => .app (hsOf f) (hsOf a)
  | _, _, .star => .unit
  | _, _, .pair a b => .pair (hsOf a) (hsOf b)
  | _, _, .fst t => .fst (hsOf t)
  | _, _, .snd t => .snd (hsOf t)
  | _, _, .zero => .lit 0
  | _, _, .succ t => .succ (hsOf t)
  | _, _, .add a b => .add (hsOf a) (hsOf b)
  | _, _, .recNat z s n => .natRec (hsOf z) (hsOf s) (hsOf n)
  | _, _, .prec a b => .prec (hsOf a) (hsOf b)
  | _, τ, .tiRec s n => .tiRec (hsOf s) (hsOf n) (hsDflt τ)

/-- **Agreement across the type erasure**: the value `x` of type `τ` and the target
value `v` denote the same object. Equality at `ℕ`; componentwise at products; at
function types, applying `v` to an argument related to `x'` yields a result related
to `x x'`. -/
def Rel [TIOrder] : (τ : Ty) → τ.interp → HsVal → Prop
  | .unit, _, v => v = .unit
  | .nat, n, v => v = .nat n
  | .prod a b, p, v => ∃ x y, v = .pair x y ∧ Rel a p.1 x ∧ Rel b p.2 y
  | .arrow a b, f, v => ∀ x w, Rel a x w → ∃ r, HsApp v w r ∧ Rel b (f x) r

/-- Related environments: every variable's value is related to the target value at
its index. -/
def RelEnv [TIOrder] {Γ : List Ty} (e : Env Γ) (ρ : List HsVal) : Prop :=
  ∀ (τ : Ty) (v : Var Γ τ), ∃ w, ρ[v.idx]? = some w ∧ Rel τ (e τ v) w

/-! ## Soundness -/

/-- **Soundness of modified realizability**: every closed derivation in HA^ω + TI(≺)
has a realizer that is a closed System T term. -/
theorem soundness_closed [TIOrder] {a : Ty} {φ : Formula [] a} (D : Deriv Ctx.nil φ) :
    ∃ t : Tm [] a, MR φ Env.nil (t.eval Env.nil) := by
  sorry

/-! ## Continuity -/

/-- **Every closed System T term of type `(ℕ → ℕ) → ℕ` denotes a continuous
functional.** -/
theorem eval_continuous2 [TIOrder] (t : Tm [] (.arrow (.arrow .nat .nat) .nat)) :
    Continuous2 (t.eval Env.nil) := by
  sorry

/-- **Soundness at type 2, with continuity**: a closed derivation of a formula whose
realizers have type `(ℕ → ℕ) → ℕ` has a continuous realizer. -/
theorem soundness_continuous2 [TIOrder] {φ : Formula [] (.arrow (.arrow .nat .nat) .nat)}
    (D : Deriv Ctx.nil φ) : ∃ F : (ℕ → ℕ) → ℕ, Continuous2 F ∧ MR φ Env.nil F := by
  sorry

/-! ## The zero test -/

/-- **No closed System T term decides whether its argument is identically zero.** -/
theorem not_decides_zero [TIOrder] (t : Tm [] (.arrow (.arrow .nat .nat) .nat)) :
    ¬ ∀ α : ℕ → ℕ, (t.eval Env.nil α = 0 ↔ ∀ k, α k = 0) := by
  sorry

/-- **The zero test is true.** -/
theorem zeroTest_interp [TIOrder] : zeroTest.interp Env.nil := by
  sorry

/-- **HA^ω + TI(≺) does not derive the zero test.** -/
theorem zeroTest_not_derivable [TIOrder] (D : Deriv Ctx.nil zeroTest) : False := by
  sorry

/-! ## Compilation -/

/-- **Compiler correctness.** In related environments, the compiled program evaluates,
and its value is related to the source term's value at the term's type. -/
theorem hsOf_correct [TIOrder] {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (e : Env Γ)
    (ρ : List HsVal) (hρ : RelEnv e ρ) : ∃ v, HsEval (hsOf t) ρ v ∧ Rel τ (t.eval e) v := by
  sorry

/-- **A closed program of type `ℕ`** evaluates to the number its source denotes, and to
nothing else. -/
theorem hsOf_closed_nat [TIOrder] (t : Tm [] .nat) :
    HsEval (hsOf t) [] (.nat (t.eval Env.nil)) ∧
      ∀ v, HsEval (hsOf t) [] v → v = .nat (t.eval Env.nil) := by
  sorry

/-- **A closed program of type `ℕ → ℕ`**, applied to any numeral, evaluates to the
value of its source at that number, and to nothing else. -/
theorem hsOf_closed_fun [TIOrder] (t : Tm [] (.arrow .nat .nat)) (n : ℕ) :
    HsEval (.app (hsOf t) (.lit n)) [] (.nat (t.eval Env.nil n)) ∧
      ∀ v, HsEval (.app (hsOf t) (.lit n)) [] v → v = .nat (t.eval Env.nil n) := by
  sorry

/-- **Soundness, compiled**: every closed derivation has a realizer that is the value of
a closed System T term, and the compiled program for that term evaluates to a value
related to the realizer. -/
theorem soundness_closed_hs [TIOrder] {a : Ty} {φ : Formula [] a} (D : Deriv Ctx.nil φ) :
    ∃ t : Tm [] a, MR φ Env.nil (t.eval Env.nil) ∧
      ∃ v, HsEval (hsOf t) [] v ∧ Rel a (t.eval Env.nil) v := by
  sorry

end HAomega
