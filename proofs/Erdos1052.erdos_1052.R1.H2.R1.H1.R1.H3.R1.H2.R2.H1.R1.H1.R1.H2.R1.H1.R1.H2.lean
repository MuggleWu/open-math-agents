import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn1
  by_cases hn0 : n = 0
  · subst n
    simp [Erdos1052.IsUnitaryPerfect]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    constructor
    · intro h
      exact ⟨h.2, prod_eq_two_mul h⟩
    · rintro ⟨hpos', hprod⟩
      have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
        rw [sum_udiv_eq_prod hpos'.ne', hprod]
      have hsplit := sum_udiv_eq_sum_proper_add (n := n) hpos'.ne'
      constructor
      · omega
      · exact hpos'
