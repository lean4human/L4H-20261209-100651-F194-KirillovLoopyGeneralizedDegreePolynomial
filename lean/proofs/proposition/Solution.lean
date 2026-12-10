-- trureturing-ref: b92dd17960b17e45b80ccb88fecbd1a9dcdd73ca
import Target
import D5.S3.Factorization.Combinatorics.LoopyGeneralizedDegree

open D5.S3.Factorization.Combinatorics.LoopyDegreeSequence

private theorem loopyGDPolynomial_eq_upstream
    (V : Finset ℕ) (E : List Edge) (ell : ℕ → ℕ) :
    loopyGDPolynomial V E ell = loopyAux V E ell := by
  induction hlen : E.length using Nat.strong_induction_on generalizing V E ell with
  | h n ih =>
    cases E with
    | nil => simp only [loopyGDPolynomial, loopyAux]
    | cons e E =>
      obtain ⟨a, b⟩ := e
      have hlt : E.length < n := by
        rw [← hlen, List.length_cons]
        exact Nat.lt_succ_self _
      by_cases hab : a = b
      · have haddLoop : addLoop ell a = loopyGDAddLoop ell a := rfl
        simpa only [loopyGDPolynomial, loopyAux, if_pos hab, haddLoop] using
          ih E.length hlt V E (loopyGDAddLoop ell a) rfl
      · have hcontractEdge : contractEdge a b = loopyGDContractEdge a b := rfl
        have hcontractLoops : contractLoops ell a b = loopyGDContractLoops ell a b := rfl
        have hmap : (E.map (loopyGDContractEdge a b)).length = E.length :=
          by simp only [List.length_map]
        have hcontract :=
          ih E.length hlt (V.erase b) (E.map (loopyGDContractEdge a b))
            (loopyGDContractLoops ell a b) hmap
        have hdelete := ih E.length hlt V E ell rfl
        simpa only [loopyGDPolynomial, loopyAux, if_neg hab, hcontractEdge, hcontractLoops] using
          congrArg₂ (fun p q : LoopyPolynomial => p + MvPolynomial.C Polynomial.X * q)
            hcontract hdelete

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Factorization.Combinatorics.LoopyGeneralizedDegree.result
  intro V W E F ell eta hG hH hL
  have hFrozen : loopyGDPolynomial V E ell = loopyGDPolynomial W F eta := by
    simpa only [loopyGDPolynomial_eq_upstream, loopy] using hL
  exact h V W E F ell eta hG hH hFrozen
