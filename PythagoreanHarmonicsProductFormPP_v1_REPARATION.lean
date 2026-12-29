import Mathlib

/-
Piece : le produit harmonique des trois rapports
pythagoriciens, en sa forme resultante de la correction
d'enonce statuee par l'addendum d'arbitrage du
2026-12-28. Les trois rapports de la corde, l'octave
(2/1), la quinte (3/2) et la quarte (4/3), portes en
copie gouvernee des objets juges de la piece des
harmoniques du premier papier de la conjecture
(PythagoreanHarmonicsProbe, en sa forme signee du
depot) : octave_ratio, fifth_ratio, fourth_ratio.
Jugement J5 de la route du prochain papier de la
conjecture Platon-Pythagore : le compagnon
multiplicatif de la somme H = 29/6 jugee en E9 du
papier publie, en ses deux formes vraies au calcul
exact. Le theoreme gouvernant est la composition
quinte-quarte, (3/2) * (4/3) = 2 : la quinte et la
quarte se composent en l'octave. Le produit des
trois rapports tient en sa valeur vraie en son
theoreme propre, (2/1) * (3/2) * (4/3) = 4, le carre
de l'octave. L'enonce designe au perimetre prepare,
qui portait ce produit triple a la valeur 2, etait
arithmetiquement faux : le noyau l'a refuse
correctement au premier jugement de la piece
d'origine, et il ne reparait en aucun siege de la
presente piece. La tetraktys tient en sa valeur 10,
candidate de la famille de J5 en l'enonce E11 du
dossier.
Jamais compilee nulle part : son lake build chez
Tomy en sera le premier jugement.
-/

namespace PythagoreanHarmonicsProductFormPP

/-- Le rapport d'octave 2/1, en copie gouvernée de l'objet jugé
`octave_ratio` de la pièce des harmoniques du premier papier. -/
noncomputable def octave_ratio : ℝ :=
  2 / 1

/-- Le rapport de quinte 3/2, en copie gouvernée de l'objet jugé
`fifth_ratio` de la pièce des harmoniques du premier papier. -/
noncomputable def fifth_ratio : ℝ :=
  3 / 2

/-- Le rapport de quarte 4/3, en copie gouvernée de l'objet jugé
`fourth_ratio` de la pièce des harmoniques du premier papier. -/
noncomputable def fourth_ratio : ℝ :=
  4 / 3

/-- Le produit harmonique des trois rapports, en son objet propre :
octave fois quinte fois quarte. -/
noncomputable def harmonicProduct : ℝ :=
  octave_ratio * fifth_ratio * fourth_ratio

/-- La tétraktys pythagoricienne 1 + 2 + 3 + 4, en copie gouvernée de
l'objet jugé `tetraktys` de la pièce des harmoniques du premier
papier. -/
def tetraktys : ℝ :=
  1 + 2 + 3 + 4

set_option maxHeartbeats 200000 in
/-- Le fait de valeur de l'octave : le rapport d'octave vaut 2. -/
theorem octave_ratio_value : octave_ratio = 2 := by
  unfold octave_ratio
  norm_num

set_option maxHeartbeats 200000 in
/-- Le fait de valeur de la quinte : le rapport de quinte vaut 3/2. -/
theorem fifth_ratio_value : fifth_ratio = 3 / 2 := by
  unfold fifth_ratio
  norm_num

set_option maxHeartbeats 200000 in
/-- Le fait de valeur de la quarte : le rapport de quarte vaut 4/3. -/
theorem fourth_ratio_value : fourth_ratio = 4 / 3 := by
  unfold fourth_ratio
  norm_num

set_option maxHeartbeats 200000 in
/-- Le théorème gouvernant, en sa forme résultante de la correction
d'énoncé : la quinte et la quarte se composent en l'octave,
(3/2) * (4/3) = 2. C'est le fait musical propre de la matière
harmonique de J5, le compagnon multiplicatif de la somme H = 29/6
jugée au premier papier : la même matière, lue en composition. -/
theorem fifth_fourth_composition_eq_two :
    fifth_ratio * fourth_ratio = 2 := by
  unfold fifth_ratio fourth_ratio
  norm_num

set_option maxHeartbeats 200000 in
/-- Le produit des trois rapports, en son théorème propre et en sa
valeur vraie : (2/1) * (3/2) * (4/3) = 4, le carré de l'octave, en
ses deux pas au calcul exact, (2/1) * (3/2) = 3 puis 3 * (4/3) = 4. -/
theorem harmonic_product_eq_four :
    octave_ratio * fifth_ratio * fourth_ratio = 4 := by
  unfold octave_ratio fifth_ratio fourth_ratio
  norm_num

set_option maxHeartbeats 200000 in
/-- Le produit harmonique en sa forme d'objet : l'objet
`harmonicProduct` vaut 4, par son théorème propre en sa valeur
vraie. -/
theorem harmonicProduct_eq_four : harmonicProduct = 4 := by
  unfold harmonicProduct
  exact harmonic_product_eq_four

set_option maxHeartbeats 200000 in
/-- La tétraktys en sa valeur, en déclaration propre : 1 + 2 + 3 + 4
vaut 10. C'est l'énoncé E11 du dossier de conception, dont la valeur
n'était portée en aucun théorème propre, promu en son objet dans la
famille de J5. -/
theorem tetraktys_eq_ten : tetraktys = 10 := by
  unfold tetraktys
  norm_num

end PythagoreanHarmonicsProductFormPP

#check @PythagoreanHarmonicsProductFormPP.octave_ratio
#print axioms PythagoreanHarmonicsProductFormPP.octave_ratio
#check @PythagoreanHarmonicsProductFormPP.fifth_ratio
#print axioms PythagoreanHarmonicsProductFormPP.fifth_ratio
#check @PythagoreanHarmonicsProductFormPP.fourth_ratio
#print axioms PythagoreanHarmonicsProductFormPP.fourth_ratio
#check @PythagoreanHarmonicsProductFormPP.harmonicProduct
#print axioms PythagoreanHarmonicsProductFormPP.harmonicProduct
#check @PythagoreanHarmonicsProductFormPP.tetraktys
#print axioms PythagoreanHarmonicsProductFormPP.tetraktys
#check @PythagoreanHarmonicsProductFormPP.octave_ratio_value
#print axioms PythagoreanHarmonicsProductFormPP.octave_ratio_value
#check @PythagoreanHarmonicsProductFormPP.fifth_ratio_value
#print axioms PythagoreanHarmonicsProductFormPP.fifth_ratio_value
#check @PythagoreanHarmonicsProductFormPP.fourth_ratio_value
#print axioms PythagoreanHarmonicsProductFormPP.fourth_ratio_value
#check @PythagoreanHarmonicsProductFormPP.fifth_fourth_composition_eq_two
#print axioms PythagoreanHarmonicsProductFormPP.fifth_fourth_composition_eq_two
#check @PythagoreanHarmonicsProductFormPP.harmonic_product_eq_four
#print axioms PythagoreanHarmonicsProductFormPP.harmonic_product_eq_four
#check @PythagoreanHarmonicsProductFormPP.harmonicProduct_eq_four
#print axioms PythagoreanHarmonicsProductFormPP.harmonicProduct_eq_four
#check @PythagoreanHarmonicsProductFormPP.tetraktys_eq_ten
#print axioms PythagoreanHarmonicsProductFormPP.tetraktys_eq_ten
