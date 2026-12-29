import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
  # Platon–Pythagore, jugement J2 : la loi générale des deux séries

  Pièce du prochain papier de la conjecture Platon–Pythagore, premier jugement
  de la route du dossier de conception du 2026-12-28. Elle juge la loi générale
  des deux séries du Timée en tout rang : la somme des puissances de 2 sur les
  rangs 0 à k vaut 2^(k+1) - 1, et la somme des puissances de 3 vaut
  (3^(k+1) - 1)/2, en formes réelles exactes. Le rang 3 du papier publié
  s'en retrouve comme cas : 15 et 40, et le total 55.

  Les définitions des deux séries reprennent en leurs corps exacts les objets
  jugés `same_series` et `other_series` de la pièce gouvernante
  `TimaeusCosmologyProbe_v2.lean` (Timée, 35b-36b), ici portés sous l'espace
  de noms propre de la présente pièce. Les sommes sont consommées en la forme
  directe `Finset.sum`.
-/

namespace TimaeusSeriesGeneralLawFormPP

/-- La série du Même : les puissances de 2, en réels. Corps identique à
l'objet jugé `same_series` de la pièce du Timée. -/
def same_series (n : ℕ) : ℝ := 2 ^ n

/-- La série de l'Autre : les puissances de 3, en réels. Corps identique à
l'objet jugé `other_series` de la pièce du Timée. -/
def other_series (n : ℕ) : ℝ := 3 ^ n

/-- Le tors de l'âme au rang n : la somme des deux séries au même rang. -/
def soul_torsion (n : ℕ) : ℝ := same_series n + other_series n

/-- Le total de l'âme sur les rangs 0 à k : la somme du tors sur
`Finset.range (k + 1)`, en forme directe `Finset.sum`. -/
def soul_total_up_to (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) (fun n => soul_torsion n)

set_option maxHeartbeats 200000 in
/-- Loi de la série du Même en forme de rang : la somme des puissances de 2
sur `Finset.range k` vaut 2^k - 1, pour tout rang k. Preuve par induction. -/
theorem sum_same_series_range (k : ℕ) :
    Finset.sum (Finset.range k) (fun n => same_series n) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    show (2 : ℝ) ^ k - 1 + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) - 1
    rw [h2]; ring

set_option maxHeartbeats 200000 in
/-- Loi de la série du Même sur les rangs 0 à k : la somme vaut 2^(k+1) - 1,
pour tout rang k. -/
theorem sum_same_series_ranks (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n => same_series n)
      = 2 ^ (k + 1) - 1 :=
  sum_same_series_range (k + 1)

set_option maxHeartbeats 200000 in
/-- Loi de la série de l'Autre en forme de rang : la somme des puissances
de 3 sur `Finset.range k` vaut (3^k - 1)/2, pour tout rang k. Preuve par
induction. -/
theorem sum_other_series_range (k : ℕ) :
    Finset.sum (Finset.range k) (fun n => other_series n) = (3 ^ k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h3 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by
      rw [pow_succ]; ring
    show ((3 : ℝ) ^ k - 1) / 2 + (3 : ℝ) ^ k = ((3 : ℝ) ^ (k + 1) - 1) / 2
    rw [h3]; ring

set_option maxHeartbeats 200000 in
/-- Loi de la série de l'Autre sur les rangs 0 à k : la somme vaut
(3^(k+1) - 1)/2, pour tout rang k. -/
theorem sum_other_series_ranks (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n => other_series n)
      = (3 ^ (k + 1) - 1) / 2 :=
  sum_other_series_range (k + 1)

set_option maxHeartbeats 400000 in
/-- Le total de l'âme en tout rang, en forme close composée des deux lois :
pour tout rang k, le total sur les rangs 0 à k vaut
(2^(k+1) - 1) + (3^(k+1) - 1)/2. -/
theorem soul_total_up_to_closed (k : ℕ) :
    soul_total_up_to k = (2 ^ (k + 1) - 1) + (3 ^ (k + 1) - 1) / 2 := by
  have h : (fun n => soul_torsion n)
      = fun n => same_series n + other_series n := rfl
  unfold soul_total_up_to
  rw [h, Finset.sum_add_distrib, sum_same_series_ranks, sum_other_series_ranks]

set_option maxHeartbeats 200000 in
/-- Le cas du rang 3, série du Même : la somme sur les quatre premiers rangs
vaut 15, le cas gouvernant du papier publié, retrouvé par calcul fini en la
forme de la pièce jugée du Timée. -/
theorem sum_same_series_rank_three :
    Finset.sum (Finset.range 4) (fun n => same_series n) = 15 := by
  unfold same_series
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

set_option maxHeartbeats 200000 in
/-- Le cas du rang 3, série de l'Autre : la somme sur les quatre premiers
rangs vaut 40, le cas gouvernant du papier publié, retrouvé par calcul fini
en la forme de la pièce jugée du Timée. -/
theorem sum_other_series_rank_three :
    Finset.sum (Finset.range 4) (fun n => other_series n) = 40 := by
  unfold other_series
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

set_option maxHeartbeats 200000 in
/-- Le cas du rang 3, total de l'âme : le total sur les rangs 0 à 3 vaut 55,
par la forme close composée au rang 3 : (2^4 - 1) + (3^4 - 1)/2 = 15 + 40. -/
theorem soul_total_rank_three : soul_total_up_to 3 = 55 := by
  rw [soul_total_up_to_closed]
  norm_num

end TimaeusSeriesGeneralLawFormPP

#check @TimaeusSeriesGeneralLawFormPP.same_series
#print axioms TimaeusSeriesGeneralLawFormPP.same_series
#check @TimaeusSeriesGeneralLawFormPP.other_series
#print axioms TimaeusSeriesGeneralLawFormPP.other_series
#check @TimaeusSeriesGeneralLawFormPP.soul_torsion
#print axioms TimaeusSeriesGeneralLawFormPP.soul_torsion
#check @TimaeusSeriesGeneralLawFormPP.soul_total_up_to
#print axioms TimaeusSeriesGeneralLawFormPP.soul_total_up_to
#check @TimaeusSeriesGeneralLawFormPP.sum_same_series_range
#print axioms TimaeusSeriesGeneralLawFormPP.sum_same_series_range
#check @TimaeusSeriesGeneralLawFormPP.sum_same_series_ranks
#print axioms TimaeusSeriesGeneralLawFormPP.sum_same_series_ranks
#check @TimaeusSeriesGeneralLawFormPP.sum_other_series_range
#print axioms TimaeusSeriesGeneralLawFormPP.sum_other_series_range
#check @TimaeusSeriesGeneralLawFormPP.sum_other_series_ranks
#print axioms TimaeusSeriesGeneralLawFormPP.sum_other_series_ranks
#check @TimaeusSeriesGeneralLawFormPP.soul_total_up_to_closed
#print axioms TimaeusSeriesGeneralLawFormPP.soul_total_up_to_closed
#check @TimaeusSeriesGeneralLawFormPP.sum_same_series_rank_three
#print axioms TimaeusSeriesGeneralLawFormPP.sum_same_series_rank_three
#check @TimaeusSeriesGeneralLawFormPP.sum_other_series_rank_three
#print axioms TimaeusSeriesGeneralLawFormPP.sum_other_series_rank_three
#check @TimaeusSeriesGeneralLawFormPP.soul_total_rank_three
#print axioms TimaeusSeriesGeneralLawFormPP.soul_total_rank_three
