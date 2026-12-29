import Mathlib

/-
Piece : le spectre de la matrice de Lucas
M_L = [[7, 3], [3, 7]] juge en ses objets propres.
Jugement J1 de la route du prochain papier de la
conjecture Platon-Pythagore, au perimetre prepare
du dossier de conception du 2026-12-28 : les deux
valeurs propres 4 et 10 en vecteurs propres
exhibes, le determinant egal a 40, la trace egale
a 14, et leurs faits compagnons (le determinant
comme produit des valeurs propres, la trace comme
leur somme).
La definition de M_L est reprise en copie
gouvernee de l'objet juge lucasCholML de la piece
du lot 420 (LucasMatrixCholeskyTauLForm_v1 en sa
REPARATION3 signee), ou le determinant 40 tient
deja juge en son objet lucasChol_det ; la presente
piece le juge a nouveau en son siege propre, avec
le spectre que le lot 420 ne portait pas.
Les valeurs propres sont portees en la forme
Module.End.HasEigenvalue sur Matrix.toLin', selon
le patron juge de la couture C28 (la sonde des
noms des coutures du bloc H_TURS, signee en sa
REPARATION2) : le patron des trois noms
hasEigenvalue_of_hasEigenvector,
mem_eigenspace_iff et toLin'_apply, le produit
porte par Matrix.mulVec en forme pleine, sans
notation infixe.
Jamais compilee nulle part : son lake build chez
Tomy en sera le premier jugement.
-/

namespace LucasMatrixSpectrumFormPP

/-- La matrice de Lucas M_L = [[7, 3], [3, 7]], en copie gouvernée de
l'objet jugé `lucasCholML` de la pièce du lot 420. -/
def lucasSpecML : Matrix (Fin 2) (Fin 2) ℝ :=
  !![7, 3; 3, 7]

/-- Le vecteur propre exhibé de la valeur propre 4 : (1, -1). -/
def eigVecFour : Fin 2 → ℝ := ![1, -1]

/-- Le vecteur propre exhibé de la valeur propre 10 : (1, 1). -/
def eigVecTen : Fin 2 → ℝ := ![1, 1]

set_option maxHeartbeats 200000 in
/-- Le vecteur (1, -1) est non nul, lu en sa première coordonnée. -/
theorem eigVecFour_ne_zero : eigVecFour ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [eigVecFour, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

set_option maxHeartbeats 200000 in
/-- Le vecteur (1, 1) est non nul, lu en sa première coordonnée. -/
theorem eigVecTen_ne_zero : eigVecTen ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [eigVecTen, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

set_option maxHeartbeats 400000 in
/-- Le produit de M_L par le vecteur (1, -1) : M_L *ᵥ (1, -1) = 4 • (1, -1),
en forme pleine Matrix.mulVec. Composantes : 7 · 1 + 3 · (-1) = 4 et
3 · 1 + 7 · (-1) = -4. -/
theorem lucasSpec_mulVec_eigVecFour :
    Matrix.mulVec lucasSpecML eigVecFour = (4 : ℝ) • eigVecFour := by
  ext i
  fin_cases i
  · simp only [lucasSpecML, eigVecFour, Matrix.mulVec, Matrix.dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
    norm_num
  · simp only [lucasSpecML, eigVecFour, Matrix.mulVec, Matrix.dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
    norm_num

set_option maxHeartbeats 400000 in
/-- Le produit de M_L par le vecteur (1, 1) : M_L *ᵥ (1, 1) = 10 • (1, 1),
en forme pleine Matrix.mulVec. Composantes : 7 · 1 + 3 · 1 = 10 et
3 · 1 + 7 · 1 = 10. -/
theorem lucasSpec_mulVec_eigVecTen :
    Matrix.mulVec lucasSpecML eigVecTen = (10 : ℝ) • eigVecTen := by
  ext i
  fin_cases i
  · simp only [lucasSpecML, eigVecTen, Matrix.mulVec, Matrix.dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
    norm_num
  · simp only [lucasSpecML, eigVecTen, Matrix.mulVec, Matrix.dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
    norm_num

set_option maxHeartbeats 200000 in
/-- La valeur propre 4 de M_L, portée par le vecteur exhibé (1, -1),
selon le patron jugé de la couture C28. -/
theorem lucasSpec_hasEigenvalue_four :
    Module.End.HasEigenvalue (Matrix.toLin' lucasSpecML) 4 := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := eigVecFour)
  refine ⟨?_, eigVecFour_ne_zero⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact lucasSpec_mulVec_eigVecFour

set_option maxHeartbeats 200000 in
/-- La valeur propre 10 de M_L, portée par le vecteur exhibé (1, 1),
selon le patron jugé de la couture C28. -/
theorem lucasSpec_hasEigenvalue_ten :
    Module.End.HasEigenvalue (Matrix.toLin' lucasSpecML) 10 := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := eigVecTen)
  refine ⟨?_, eigVecTen_ne_zero⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact lucasSpec_mulVec_eigVecTen

set_option maxHeartbeats 200000 in
/-- Le déterminant de M_L vaut 40, par Matrix.det_fin_two_of, la route
jugée au lot 420 en son objet lucasChol_det. -/
theorem lucasSpec_det : lucasSpecML.det = 40 := by
  show Matrix.det !![(7 : ℝ), 3; 3, 7] = 40
  rw [Matrix.det_fin_two_of]
  norm_num

set_option maxHeartbeats 200000 in
/-- La trace de M_L vaut 14, somme des entrées diagonales 7 + 7. -/
theorem lucasSpec_trace : lucasSpecML.trace = 14 := by
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, lucasSpecML,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

set_option maxHeartbeats 200000 in
/-- Fait compagnon : le déterminant de M_L est le produit de ses deux
valeurs propres, 4 · 10 = 40. -/
theorem lucasSpec_det_eq_eigenvalue_product : lucasSpecML.det = 4 * 10 := by
  rw [lucasSpec_det]
  norm_num

set_option maxHeartbeats 200000 in
/-- Fait compagnon : la trace de M_L est la somme de ses deux valeurs
propres, 4 + 10 = 14. -/
theorem lucasSpec_trace_eq_eigenvalue_sum : lucasSpecML.trace = 4 + 10 := by
  rw [lucasSpec_trace]
  norm_num

end LucasMatrixSpectrumFormPP

#check @LucasMatrixSpectrumFormPP.lucasSpecML
#print axioms LucasMatrixSpectrumFormPP.lucasSpecML
#check @LucasMatrixSpectrumFormPP.eigVecFour
#print axioms LucasMatrixSpectrumFormPP.eigVecFour
#check @LucasMatrixSpectrumFormPP.eigVecTen
#print axioms LucasMatrixSpectrumFormPP.eigVecTen
#check @LucasMatrixSpectrumFormPP.eigVecFour_ne_zero
#print axioms LucasMatrixSpectrumFormPP.eigVecFour_ne_zero
#check @LucasMatrixSpectrumFormPP.eigVecTen_ne_zero
#print axioms LucasMatrixSpectrumFormPP.eigVecTen_ne_zero
#check @LucasMatrixSpectrumFormPP.lucasSpec_mulVec_eigVecFour
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_mulVec_eigVecFour
#check @LucasMatrixSpectrumFormPP.lucasSpec_mulVec_eigVecTen
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_mulVec_eigVecTen
#check @LucasMatrixSpectrumFormPP.lucasSpec_hasEigenvalue_four
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_hasEigenvalue_four
#check @LucasMatrixSpectrumFormPP.lucasSpec_hasEigenvalue_ten
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_hasEigenvalue_ten
#check @LucasMatrixSpectrumFormPP.lucasSpec_det
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_det
#check @LucasMatrixSpectrumFormPP.lucasSpec_trace
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_trace
#check @LucasMatrixSpectrumFormPP.lucasSpec_det_eq_eigenvalue_product
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_det_eq_eigenvalue_product
#check @LucasMatrixSpectrumFormPP.lucasSpec_trace_eq_eigenvalue_sum
#print axioms LucasMatrixSpectrumFormPP.lucasSpec_trace_eq_eigenvalue_sum
