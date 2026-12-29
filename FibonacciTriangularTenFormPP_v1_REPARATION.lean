import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Tactic.NormNum

/-!
  # Platon–Pythagore, jugement J4 : le nombre 55 en sa lecture triangulaire

  Pièce du prochain papier de la conjecture Platon–Pythagore, quatrième
  jugement de la route du dossier de conception du 2026-12-28. Elle porte en
  jugement la lecture triangulaire du nombre 55 du papier publié (son
  énoncé E12, calculé exactement au papier, non jugé en déclaration
  propre) : le dixième nombre de Fibonacci égale la somme des entiers de 1
  à 10, en `Nat.fib 10` contre la somme finie exacte ; et la somme de la
  tétraktys prolongée en sa forme : la somme des entiers de 1 à 4 vaut 10,
  la valeur de la tétraktys jugée en ses définitions au premier papier
  (son énoncé E11). Les lectures du nombre 55 tiennent alors jugées en
  leurs trois espèces : Fibonacci (E6, E7 du papier publié), Timée (E5),
  triangulaire (la présente pièce).

  Le fait gouvernant F₁₀ = 55 tient jugé en pas des théorèmes de la pièce
  du Timée `TimaeusCosmologyProbe_v2.lean`, par calcul définitionnel sur
  `Nat.fib 10` ; la présente pièce le consomme en cette forme. Les sommes
  sont consommées en la forme directe `Finset.sum`.
-/

namespace FibonacciTriangularTenFormPP

/-- La somme triangulaire au rang n : la somme des entiers de 1 à n, en
forme directe `Finset.sum` sur `Finset.range n` de la fonction successeur
k ↦ k + 1. -/
def triangularSum (n : ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun k => k + 1)

set_option maxHeartbeats 200000 in
/-- La tétraktys prolongée en sa forme : la somme des entiers de 1 à 4
vaut 10, par calcul fini en la route des sommes jugées de la lignée. -/
theorem triangularSum_four : triangularSum 4 = 10 := by
  unfold triangularSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]

set_option maxHeartbeats 200000 in
/-- Le fait gouvernant de la lecture triangulaire : le dixième nombre de
Fibonacci égale la somme des entiers de 1 à 10, en `Nat.fib 10` contre la
somme finie exacte, par calcul fini en la route des sommes jugées de la
lignée ; le membre de Fibonacci est consommé en sa valeur définitionnelle
55, en la forme jugée de la pièce du Timée. -/
theorem fib_ten_eq_triangularSum_ten : Nat.fib 10 = triangularSum 10 := by
  have hfib : Nat.fib 10 = 55 := rfl
  unfold triangularSum
  rw [hfib, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]

set_option maxHeartbeats 200000 in
/-- La valeur triangulaire en son fait : la somme des entiers de 1 à 10
vaut 55, transportée du fait gouvernant par la valeur définitionnelle de
F₁₀ en sa forme jugée. -/
theorem triangularSum_ten : triangularSum 10 = 55 := by
  have hfib : Nat.fib 10 = 55 := rfl
  rw [← fib_ten_eq_triangularSum_ten]
  exact hfib

end FibonacciTriangularTenFormPP

#check @FibonacciTriangularTenFormPP.triangularSum
#print axioms FibonacciTriangularTenFormPP.triangularSum
#check @FibonacciTriangularTenFormPP.triangularSum_four
#print axioms FibonacciTriangularTenFormPP.triangularSum_four
#check @FibonacciTriangularTenFormPP.fib_ten_eq_triangularSum_ten
#print axioms FibonacciTriangularTenFormPP.fib_ten_eq_triangularSum_ten
#check @FibonacciTriangularTenFormPP.triangularSum_ten
#print axioms FibonacciTriangularTenFormPP.triangularSum_ten
