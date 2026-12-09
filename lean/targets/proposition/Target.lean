import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

/-- Each list entry is an edge occurrence. The accumulator can also hold loops. -/
def loopyGDValid (V : Finset ℕ) (E : List (ℕ × ℕ)) (ell : ℕ → ℕ) : Prop :=
  (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) ∧ ∀ v, v ∉ V → ell v = 0

/-- Identify `b` with `a` when contracting the edge `(a, b)`. -/
def loopyGDContractVertex (a b v : ℕ) : ℕ := if v = b then a else v

def loopyGDContractEdge (a b : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (loopyGDContractVertex a b e.1, loopyGDContractVertex a b e.2)

def loopyGDAddLoop (ell : ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  Function.update ell a (ell a + 1)

/-- Merge the loop counts and retain the contracted edge as one more loop. -/
def loopyGDContractLoops (ell : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ := fun v =>
  if v = a then ell a + ell b + 1 else if v = b then 0 else ell v

/-- The ordinary loopy polynomial. The coefficient-ring indeterminate is `t`. -/
noncomputable def loopyGDPolynomial : Finset ℕ → List (ℕ × ℕ) → (ℕ → ℕ) →
    MvPolynomial ℕ (Polynomial ℤ)
  | V, [], ell => ∏ v ∈ V, MvPolynomial.X (ell v)
  | V, (a, b) :: E, ell =>
      if a = b then
        loopyGDPolynomial V E (loopyGDAddLoop ell a)
      else
        loopyGDPolynomial (V.erase b) (E.map (loopyGDContractEdge a b))
            (loopyGDContractLoops ell a b) +
          MvPolynomial.C Polynomial.X * loopyGDPolynomial V E ell
termination_by V E ell => E.length
decreasing_by all_goals simp_wf

/-- A loop counts once among the edges inside its vertex subset. -/
def loopyGDInside (E : List (ℕ × ℕ)) (ell : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).length + ∑ v ∈ S, ell v

/-- Crossing edges have exactly one endpoint in the subset. -/
def loopyGDCrossing (E : List (ℕ × ℕ)) (S : Finset ℕ) : ℕ :=
  (E.filter fun e => (e.1 ∈ S) ≠ (e.2 ∈ S)).length

/-- Multiplicity of each exponent triple is its coefficient in the generalized degree polynomial. -/
def loopyGDTriples (V : Finset ℕ) (E : List (ℕ × ℕ)) (ell : ℕ → ℕ) :
    Multiset (ℕ × ℕ × ℕ) :=
  V.powerset.val.map fun S => (S.card, loopyGDInside E ell S, loopyGDCrossing E S)

def wishpool_target_prop : Prop :=
  ∀ (V W : Finset ℕ) (E F : List (ℕ × ℕ)) (ell eta : ℕ → ℕ),
    loopyGDValid V E ell → loopyGDValid W F eta →
      loopyGDPolynomial V E ell = loopyGDPolynomial W F eta →
        loopyGDTriples V E ell = loopyGDTriples W F eta
