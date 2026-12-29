/-
Piece PlatoPythagorasLSQ006GapForm_v1 : l ecart
EQ-LSQ-006 de la conjecture Platon-Pythagore,
porte au noyau en son identite exacte, son signe
derive et ses deux encadrements. Lignee :
l audit EQ-LSQ-006 solde le 2026-12-29
(~/workspace/audit_eq_lsq_006_20261229/audit.md,
MD5 493c53da8ef4bf2969fa51740176da4b), en ses
verdicts gouvernants ; le siege EQ-LSQ-006 de la
section 7.2 du Papier II mis a jour
(LaConjecturePlatonPythagoreII, PDF MD5
59782aed0fda45626f0b09633befdce4), en ses formes
vraies ; l ordre de Tomy du 2026-12-29 : creer
la piece, la juger en Lean, puis mettre a jour
le depot et le papier en leurs gestes propres.

LES OBJETS. La somme X des trois termes du
siege, en phi = (1 + sqrt 5) / 2 et pi :
  term1 = phi^(-10) / 10,
  term2 = phi^12 / (100 pi^2),
  term3 = phi^5,
  sumX = term1 + term2 + term3,
  gapDelta = sumX - 137 / 12.
L ecart tient en une seule forme close, juge
en gap_eq_closed :
  gapDelta = ((70 - 75 sqrt 5) pi^2 + 483
    + 216 sqrt 5) / (300 pi^2),
et en l ecriture du script en gap_eq_closed_script,
les deux ecritures a difference symbolique
exactement zero a l audit. Le signe tient en sa
substance derivee : gapDelta = coefA + coefB / pi^2
avec coefA = 7 / 30 - sqrt 5 / 4 < 0 et
coefB = phi^12 / 100 > 0, d ou l equivalence
gap_pos_iff : 0 < gapDelta si et seulement si
pi^2 < piSqIdeal, le point de rupture en sa forme
vraie piSqIdeal = 22962 / 4645 + 10269 sqrt 5 / 4645.
Les encadrements juges : l encadrement grossier
0 < gapDelta < 1 / 1762, et l encadrement fin de
la reduite |gapDelta - 29 / 51110| < 1 / 10^11,
porte aussi en sa forme en X en sumX_fine.

LA ROUTE, en sa forme reparee au pin (Lean
v4.7.0, Mathlib a45ae637). Pas 1 : l identite par
l echelle des puissances de phi, chaque pas en
linear_combination sur phi^2 = phi + 1, et le
fait (sqrt 5)^2 = 5 en tete en sqrt_five_sq --
le siege nomme de l audit, que ring seul ne
porte pas. Pas 2 : les noms annonces
Real.pi_gt_d6 et Real.pi_lt_d6 tiennent absents
du pin ; ses formes gouvernantes y sont
Real.pi_gt_3141592 et Real.pi_lt_3141593, qui
portent le signe, et la paire de series
Real.pi_gt_sqrtTwoAddSeries et
Real.pi_lt_sqrtTwoAddSeries. Pas 3 : la fenetre
fine tient portee en entier par la chaine des
series au rang gouvernant, en series18_lower et
series18_upper, puis pi_gt_18 et pi_lt_18.

LES SIEGES NOMMES, en leurs especes exactes.
Siege des decimales : les bornes decimales du
pin certifient gapDelta > 0 en leur marge pleine,
et gapDelta < 0,00056754 en leur largeur, mais
non gapDelta < 1 / 1762 : il y manque
2,5 x 10^(-9), au calcul exact consigne au
dossier de fabrication. La borne haute grossiere
tient donc portee par la chaine des series, en
son siege propre, jamais pretee aux decimales.
Siege du rang : le plancher de rang 17 pose a
l audit porte le cote haut de la fenetre fine
mais non son cote bas, court de 1,76 x 10^(-12)
au calcul exact ; le rang gouvernant est 18,
et c est lui que la chaine porte.
Siege definitionnel : l equation de recurrence
de sqrtTwoAddSeries tient portee par rfl en
sqrtTwoAddSeries_step, l equation propre de la
definition au pin ; le premier jugement la
confirmera en son siege.

LES RESTES NOMMES, en tete de piece.
R-AUDIT-LSQ006-FENETRE-SERIES : la fenetre
± 10^(-11) autour de la reduite 29 / 51110,
vraie au calcul en son ecart de 3,45 x 10^(-12),
tient portee au noyau par la presente piece en
gap_bounds, gap_fine et sumX_fine ; le reste
tient decharge sous reserve du premier jugement
de l oracle.
R-AUDIT-LSQ006-PROVENANCE-15862 : l approximant
9 / 15862 de l etude tient sans provenance par
la fraction continue ; la presente piece ne le
porte pas -- la reduite 29 / 51110 y tient en
son siege, et le reste tient reconduit en son
espece.

PIECE JAMAIS COMPILEE NULLE PART. La preparation
tient en lecture statique seule : les noms
verifies aux sources du pin, les formes lues aux
documents gouvernants, les constantes calculees
en arithmetique exacte. Le build de l oracle de
Tomy en est le premier jugement, en son siege
propre. Aucun sorry, aucun decide, aucun
native_decide, aucun nlinarith au corps ; les
prints en la regle durcie, apres chaque theoreme
et en son propre siege.
-/
import Mathlib

namespace QuasiMath.PlatoPythagorasLSQ006GapForm_v1

open Real

/-- Le nombre d or du siege, en sa forme au papier. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Le fait de tete de la route : (sqrt 5)^2 = 5. -/
theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
#print sqrt_five_sq
#print axioms sqrt_five_sq

/-- La definition de phi, en son equation. -/
theorem phi_eq : phi = (1 + Real.sqrt 5) / 2 := rfl
#print phi_eq
#print axioms phi_eq

/-- phi est positif. -/
theorem phi_pos : 0 < phi := by
  show (0 : ℝ) < (1 + Real.sqrt 5) / 2
  apply div_pos _ (by norm_num)
  have h : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith
#print phi_pos
#print axioms phi_pos

/-- L equation du nombre d or : phi^2 = phi + 1. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1
  linear_combination (1 / 4 : ℝ) * sqrt_five_sq
#print phi_sq
#print axioms phi_sq

/-- L echelle : phi^5 = 5 phi + 3. -/
theorem phi_pow_five : phi ^ 5 = 5 * phi + 3 := by
  linear_combination (phi ^ 3 + phi ^ 2 + 2 * phi + 3) * phi_sq
#print phi_pow_five
#print axioms phi_pow_five

/-- L echelle : phi^10 = 55 phi + 34. -/
theorem phi_pow_ten : phi ^ 10 = 55 * phi + 34 := by
  linear_combination (phi ^ 8 + phi ^ 7 + 2 * phi ^ 6 + 3 * phi ^ 5 + 5 * phi ^ 4
    + 8 * phi ^ 3 + 13 * phi ^ 2 + 21 * phi + 34) * phi_sq
#print phi_pow_ten
#print axioms phi_pow_ten

/-- L echelle : phi^12 = 144 phi + 89. -/
theorem phi_pow_twelve : phi ^ 12 = 144 * phi + 89 := by
  linear_combination (phi ^ 10 + phi ^ 9 + 2 * phi ^ 8 + 3 * phi ^ 7 + 5 * phi ^ 6
    + 8 * phi ^ 5 + 13 * phi ^ 4 + 21 * phi ^ 3 + 34 * phi ^ 2 + 55 * phi + 89) * phi_sq
#print phi_pow_twelve
#print axioms phi_pow_twelve

/-- phi^5 en forme close sur sqrt 5. -/
theorem phi_pow_five_closed : phi ^ 5 = (11 + 5 * Real.sqrt 5) / 2 := by
  rw [phi_pow_five]
  show 5 * ((1 + Real.sqrt 5) / 2) + 3 = (11 + 5 * Real.sqrt 5) / 2
  ring
#print phi_pow_five_closed
#print axioms phi_pow_five_closed

/-- phi^10 en forme close sur sqrt 5. -/
theorem phi_pow_ten_closed : phi ^ 10 = (123 + 55 * Real.sqrt 5) / 2 := by
  rw [phi_pow_ten]
  show 55 * ((1 + Real.sqrt 5) / 2) + 34 = (123 + 55 * Real.sqrt 5) / 2
  ring
#print phi_pow_ten_closed
#print axioms phi_pow_ten_closed

/-- phi^12 en forme close sur sqrt 5. -/
theorem phi_pow_twelve_closed : phi ^ 12 = 161 + 72 * Real.sqrt 5 := by
  rw [phi_pow_twelve]
  show 144 * ((1 + Real.sqrt 5) / 2) + 89 = 161 + 72 * Real.sqrt 5
  ring
#print phi_pow_twelve_closed
#print axioms phi_pow_twelve_closed

/-- L inverse de phi^10, en forme close. -/
theorem phi_pow_ten_inv : (phi ^ 10)⁻¹ = (123 - 55 * Real.sqrt 5) / 2 := by
  rw [phi_pow_ten_closed]
  apply inv_eq_of_mul_eq_one_right
  linear_combination (-(3025 / 4) : ℝ) * sqrt_five_sq
#print phi_pow_ten_inv
#print axioms phi_pow_ten_inv

/-- La puissance entiere negative, en sa forme d inverse. -/
theorem phi_zpow_neg_ten : phi ^ (-10 : ℤ) = (phi ^ 10)⁻¹ := by
  have h := zpow_neg phi ((10 : ℕ) : ℤ)
  rw [zpow_natCast] at h
  exact h
#print phi_zpow_neg_ten
#print axioms phi_zpow_neg_ten

/-- Le premier terme de la somme, en sa forme au papier. -/
noncomputable def term1 : ℝ := phi ^ (-10 : ℤ) / 10

/-- Le terme transcendant de la somme. -/
noncomputable def term2 : ℝ := phi ^ 12 / (100 * π ^ 2)

/-- Le troisieme terme de la somme. -/
noncomputable def term3 : ℝ := phi ^ 5

/-- La somme X des trois termes. -/
noncomputable def sumX : ℝ := term1 + term2 + term3

/-- L ecart du siege : gapDelta = X - 137 / 12. -/
noncomputable def gapDelta : ℝ := sumX - 137 / 12

/-- La part algebrique A de l ecart, en forme close. -/
noncomputable def coefA : ℝ := 7 / 30 - Real.sqrt 5 / 4

/-- La part B de l ecart : coefB = phi^12 / 100. -/
noncomputable def coefB : ℝ := phi ^ 12 / 100

/-- Le point de rupture : piSqIdeal = coefB / (-coefA). -/
noncomputable def piSqIdeal : ℝ := coefB / -coefA

/-- La part algebrique de l ecart, en forme close :
term1 + term3 - 137 / 12 = 7 / 30 - sqrt 5 / 4. -/
theorem algebraic_part : term1 + term3 - 137 / 12 = 7 / 30 - Real.sqrt 5 / 4 := by
  have h1 : term1 = (123 - 55 * Real.sqrt 5) / 20 := by
    show phi ^ (-10 : ℤ) / 10 = (123 - 55 * Real.sqrt 5) / 20
    rw [phi_zpow_neg_ten, phi_pow_ten_inv]; ring
  have h3 : term3 = (11 + 5 * Real.sqrt 5) / 2 := by
    show phi ^ 5 = (11 + 5 * Real.sqrt 5) / 2
    rw [phi_pow_five_closed]
  rw [h1, h3]; ring
#print algebraic_part
#print axioms algebraic_part

/-- La part transcendante, depliee :
phi^12 / (100 pi^2) = (1 + sqrt 5)^12 / (409600 pi^2). -/
theorem transcendent_part : term2 = (1 + Real.sqrt 5) ^ 12 / (409600 * π ^ 2) := by
  show phi ^ 12 / (100 * π ^ 2) = (1 + Real.sqrt 5) ^ 12 / (409600 * π ^ 2)
  have h2phi : (1 + Real.sqrt 5) = 2 * phi := by
    show (1 + Real.sqrt 5) = 2 * ((1 + Real.sqrt 5) / 2); ring
  rw [h2phi, mul_pow, phi_pow_twelve_closed]
  have hpi2 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi2]
  ring
#print transcendent_part
#print axioms transcendent_part

/-- L ecart en sa forme eclatee : gapDelta = coefA + coefB / pi^2. -/
theorem gap_eq_split : gapDelta = coefA + coefB / π ^ 2 := by
  have h13 : term1 + term3 - 137 / 12 = coefA := algebraic_part
  have h2 : term2 = coefB / π ^ 2 := by
    show phi ^ 12 / (100 * π ^ 2) = (phi ^ 12 / 100) / π ^ 2
    rw [div_div]
  show (term1 + term2 + term3) - 137 / 12 = coefA + coefB / π ^ 2
  linarith [h13, h2]
#print gap_eq_split
#print axioms gap_eq_split

/-- L identite exacte de l ecart, en sa forme close unique
(l ecriture de la route). -/
theorem gap_eq_closed :
    gapDelta = ((70 - 75 * Real.sqrt 5) * π ^ 2 + 483 + 216 * Real.sqrt 5) / (300 * π ^ 2) := by
  have hcoefA : coefA = 7 / 30 - Real.sqrt 5 / 4 := rfl
  have hcoefB : coefB = (161 + 72 * Real.sqrt 5) / 100 := by
    show phi ^ 12 / 100 = (161 + 72 * Real.sqrt 5) / 100
    rw [phi_pow_twelve_closed]
  rw [gap_eq_split, hcoefA, hcoefB]
  have hpi2 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi2]
  ring
#print gap_eq_closed
#print axioms gap_eq_closed

/-- L identite exacte de l ecart, en l ecriture du script ;
les deux ecritures ne different que par la distribution
du denominateur. -/
theorem gap_eq_closed_script :
    gapDelta = (-75 * Real.sqrt 5 * π ^ 2 + 216 * Real.sqrt 5 + 483 + 70 * π ^ 2) / (300 * π ^ 2) := by
  rw [gap_eq_closed]
  have hpi2 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi2]
  ring
#print gap_eq_closed_script
#print axioms gap_eq_closed_script

/-- sqrt 5 excede 2, par elevation au carre. -/
theorem sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
#print sqrt_five_gt_two
#print axioms sqrt_five_gt_two

/-- L encadrement grossier de sqrt 5, borne basse,
par elevation au carre. -/
theorem sqrt_five_gt_coarse : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
#print sqrt_five_gt_coarse
#print axioms sqrt_five_gt_coarse

/-- L encadrement grossier de sqrt 5, borne haute,
par elevation au carre. -/
theorem sqrt_five_lt_coarse : Real.sqrt 5 < (2237 : ℝ) / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
#print sqrt_five_lt_coarse
#print axioms sqrt_five_lt_coarse

/-- La part A est negative : coefA < 0. -/
theorem coefA_neg : coefA < 0 := by
  show (7 : ℝ) / 30 - Real.sqrt 5 / 4 < 0
  have h := sqrt_five_gt_coarse
  linarith [h]
#print coefA_neg
#print axioms coefA_neg

/-- La part B est positive : 0 < coefB. -/
theorem coefB_pos : 0 < coefB := by
  show (0 : ℝ) < phi ^ 12 / 100
  apply div_pos _ (by norm_num)
  exact pow_pos phi_pos 12
#print coefB_pos
#print axioms coefB_pos

/-- Le point de rupture, en sa forme vraie :
piSqIdeal = 22962 / 4645 + 10269 sqrt 5 / 4645. -/
theorem piSqIdeal_closed :
    piSqIdeal = 22962 / 4645 + 10269 * Real.sqrt 5 / 4645 := by
  have hA : -coefA = (15 * Real.sqrt 5 - 14) / 60 := by
    show -(7 / 30 - Real.sqrt 5 / 4) = (15 * Real.sqrt 5 - 14) / 60; ring
  have hB : coefB = (161 + 72 * Real.sqrt 5) / 100 := by
    show phi ^ 12 / 100 = (161 + 72 * Real.sqrt 5) / 100
    rw [phi_pow_twelve_closed]
  have hne : (-coefA) ≠ 0 := by
    rw [hA]
    apply ne_of_gt
    apply div_pos _ (by norm_num)
    have h2 := sqrt_five_gt_two; linarith [h2]
  have hprod : (22962 + 10269 * Real.sqrt 5) / 4645 * (-coefA) = coefB := by
    rw [hA, hB]
    linear_combination (10269 / 18580 : ℝ) * sqrt_five_sq
  have hcancel : piSqIdeal * (-coefA) = coefB := by
    show (coefB / -coefA) * (-coefA) = coefB
    exact div_mul_cancel₀ coefB hne
  have hval : piSqIdeal = (22962 + 10269 * Real.sqrt 5) / 4645 :=
    mul_right_cancel₀ hne (by rw [hcancel, hprod])
  rw [hval]; ring
#print piSqIdeal_closed
#print axioms piSqIdeal_closed

/-- Le signe de l ecart, en son equivalence derivee :
0 < gapDelta si et seulement si pi^2 < piSqIdeal. -/
theorem gap_pos_iff : 0 < gapDelta ↔ π ^ 2 < piSqIdeal := by
  have hA : coefA < 0 := coefA_neg
  have hpi2 : (0 : ℝ) < π ^ 2 := pow_pos Real.pi_pos 2
  have hpi2ne : (π : ℝ) ^ 2 ≠ 0 := ne_of_gt hpi2
  have hnum : gapDelta = (coefA * π ^ 2 + coefB) / π ^ 2 := by
    rw [gap_eq_split]; field_simp [hpi2ne]
  constructor
  · intro h
    rw [hnum] at h
    have hN : 0 < coefA * π ^ 2 + coefB := by
      have hmul : (coefA * π ^ 2 + coefB) / π ^ 2 * π ^ 2
          = coefA * π ^ 2 + coefB := div_mul_cancel₀ _ hpi2ne
      have hpos : (0 : ℝ) < (coefA * π ^ 2 + coefB) / π ^ 2 * π ^ 2 :=
        mul_pos h hpi2
      rwa [hmul] at hpos
    show π ^ 2 < coefB / -coefA
    rw [lt_div_iff (by linarith : (0 : ℝ) < -coefA)]
    have hprod : π ^ 2 * -coefA = -(coefA * π ^ 2) := by ring
    rw [hprod]; linarith [hN]
  · intro h
    have h' : π ^ 2 < coefB / -coefA := h
    rw [lt_div_iff (by linarith : (0 : ℝ) < -coefA)] at h'
    have hprod : π ^ 2 * -coefA = -(coefA * π ^ 2) := by ring
    rw [hprod] at h'
    have hN : 0 < coefA * π ^ 2 + coefB := by linarith [h']
    rw [hnum]
    exact div_pos hN hpi2
#print gap_pos_iff
#print axioms gap_pos_iff

/-- pi^2 siege sous le point de rupture, aux bornes
decimales du pin et a l encadrement grossier de sqrt 5. -/
theorem pi_sq_lt_ideal : π ^ 2 < piSqIdeal := by
  rw [piSqIdeal_closed]
  have h1 : π ^ 2 < (3.141593 : ℝ) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_lt_mul Real.pi_lt_3141593 (le_of_lt Real.pi_lt_3141593)
      Real.pi_pos (by norm_num)
  have h2 : (3.141593 : ℝ) ^ 2
      < 22962 / 4645 + 10269 * (2236 / 1000 : ℝ) / 4645 := by norm_num
  have h3 : (22962 : ℝ) / 4645 + 10269 * (2236 / 1000) / 4645
      < 22962 / 4645 + 10269 * Real.sqrt 5 / 4645 := by
    apply add_lt_add_left
    rw [div_lt_div_right (by norm_num : (0 : ℝ) < 4645)]
    exact mul_lt_mul_of_pos_left sqrt_five_gt_coarse (by norm_num)
  exact lt_trans (lt_trans h1 h2) h3
#print pi_sq_lt_ideal
#print axioms pi_sq_lt_ideal

/-- Le signe de l ecart, juge : 0 < gapDelta. -/
theorem gap_pos : 0 < gapDelta := gap_pos_iff.mpr pi_sq_lt_ideal
#print gap_pos
#print axioms gap_pos

/-- L equation de recurrence de la serie, en son siege
definitionnel : sqrtTwoAddSeries x (n + 1)
= sqrt (2 + sqrtTwoAddSeries x n), par rfl. -/
theorem sqrtTwoAddSeries_step (x : ℝ) (n : ℕ) :
    Real.sqrtTwoAddSeries x (n + 1) = Real.sqrt (2 + Real.sqrtTwoAddSeries x n) := rfl
#print sqrtTwoAddSeries_step
#print axioms sqrtTwoAddSeries_step

/-- La chaine des series au rang 18, borne basse :
chaque pas est un encadrement rationnel par elevation
au carre, sur la grille 1 / 10^22. -/
theorem series18_lower : (1.9999999999640945883545 : ℝ) ≤ Real.sqrtTwoAddSeries 0 18 := by
  have h0 : (0 : ℝ) ≤ Real.sqrtTwoAddSeries 0 0 :=
    Real.sqrtTwoAddSeries_zero_nonneg 0
  have h1 : (1.4142135623730950488016 : ℝ) ≤ Real.sqrtTwoAddSeries 0 1 := by
    show (1.4142135623730950488016 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (0 + 1)
    rw [sqrtTwoAddSeries_step, Real.sqrtTwoAddSeries_zero]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : (1.8477590650225735122563 : ℝ) ≤ Real.sqrtTwoAddSeries 0 2 := by
    show (1.8477590650225735122563 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (1 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.8477590650225735122563 : ℝ) ^ 2 ≤ 2 + (1.4142135623730950488016 : ℝ) := by norm_num
      linarith [h1]
  have h3 : (1.9615705608064608982523 : ℝ) ≤ Real.sqrtTwoAddSeries 0 3 := by
    show (1.9615705608064608982523 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (2 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9615705608064608982523 : ℝ) ^ 2 ≤ 2 + (1.8477590650225735122563 : ℝ) := by norm_num
      linarith [h2]
  have h4 : (1.9903694533443937724896 : ℝ) ≤ Real.sqrtTwoAddSeries 0 4 := by
    show (1.9903694533443937724896 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (3 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9903694533443937724896 : ℝ) ^ 2 ≤ 2 + (1.9615705608064608982523 : ℝ) := by norm_num
      linarith [h3]
  have h5 : (1.9975909124103447854295 : ℝ) ≤ Real.sqrtTwoAddSeries 0 5 := by
    show (1.9975909124103447854295 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (4 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9975909124103447854295 : ℝ) ^ 2 ≤ 2 + (1.9903694533443937724896 : ℝ) := by norm_num
      linarith [h4]
  have h6 : (1.9993976373924084402315 : ℝ) ≤ Real.sqrtTwoAddSeries 0 6 := by
    show (1.9993976373924084402315 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (5 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9993976373924084402315 : ℝ) ^ 2 ≤ 2 + (1.9975909124103447854295 : ℝ) := by norm_num
      linarith [h5]
  have h7 : (1.9998494036782890818432 : ℝ) ≤ Real.sqrtTwoAddSeries 0 7 := by
    show (1.9998494036782890818432 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (6 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9998494036782890818432 : ℝ) ^ 2 ≤ 2 + (1.9993976373924084402315 : ℝ) := by norm_num
      linarith [h6]
  have h8 : (1.9999623505652022853139 : ℝ) ≤ Real.sqrtTwoAddSeries 0 8 := by
    show (1.9999623505652022853139 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (7 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999623505652022853139 : ℝ) ^ 2 ≤ 2 + (1.9998494036782890818432 : ℝ) := by norm_num
      linarith [h7]
  have h9 : (1.9999905876191523430231 : ℝ) ≤ Real.sqrtTwoAddSeries 0 9 := by
    show (1.9999905876191523430231 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (8 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999905876191523430231 : ℝ) ^ 2 ≤ 2 + (1.9999623505652022853139 : ℝ) := by norm_num
      linarith [h8]
  have h10 : (1.9999976469034038198580 : ℝ) ≤ Real.sqrtTwoAddSeries 0 10 := by
    show (1.9999976469034038198580 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (9 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999976469034038198580 : ℝ) ^ 2 ≤ 2 + (1.9999905876191523430231 : ℝ) := by norm_num
      linarith [h9]
  have h11 : (1.9999994117257644383204 : ℝ) ≤ Real.sqrtTwoAddSeries 0 11 := by
    show (1.9999994117257644383204 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (10 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999994117257644383204 : ℝ) ^ 2 ≤ 2 + (1.9999976469034038198580 : ℝ) := by norm_num
      linarith [h10]
  have h12 : (1.9999998529314357022894 : ℝ) ≤ Real.sqrtTwoAddSeries 0 12 := by
    show (1.9999998529314357022894 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (11 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999998529314357022894 : ℝ) ^ 2 ≤ 2 + (1.9999994117257644383204 : ℝ) := by norm_num
      linarith [h11]
  have h13 : (1.9999999632328585876166 : ℝ) ≤ Real.sqrtTwoAddSeries 0 13 := by
    show (1.9999999632328585876166 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (12 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999999632328585876166 : ℝ) ^ 2 ≤ 2 + (1.9999998529314357022894 : ℝ) := by norm_num
      linarith [h12]
  have h14 : (1.9999999908082146257819 : ℝ) ≤ Real.sqrtTwoAddSeries 0 14 := by
    show (1.9999999908082146257819 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (13 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999999908082146257819 : ℝ) ^ 2 ≤ 2 + (1.9999999632328585876166 : ℝ) := by norm_num
      linarith [h13]
  have h15 : (1.9999999977020536551253 : ℝ) ≤ Real.sqrtTwoAddSeries 0 15 := by
    show (1.9999999977020536551253 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (14 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999999977020536551253 : ℝ) ^ 2 ≤ 2 + (1.9999999908082146257819 : ℝ) := by norm_num
      linarith [h14]
  have h16 : (1.9999999994255134136988 : ℝ) ≤ Real.sqrtTwoAddSeries 0 16 := by
    show (1.9999999994255134136988 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (15 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999999994255134136988 : ℝ) ^ 2 ≤ 2 + (1.9999999977020536551253 : ℝ) := by norm_num
      linarith [h15]
  have h17 : (1.9999999998563783534195 : ℝ) ≤ Real.sqrtTwoAddSeries 0 17 := by
    show (1.9999999998563783534195 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (16 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999999998563783534195 : ℝ) ^ 2 ≤ 2 + (1.9999999994255134136988 : ℝ) := by norm_num
      linarith [h16]
  have h18 : (1.9999999999640945883545 : ℝ) ≤ Real.sqrtTwoAddSeries 0 18 := by
    show (1.9999999999640945883545 : ℝ) ≤ Real.sqrtTwoAddSeries 0 (17 + 1)
    rw [sqrtTwoAddSeries_step]
    refine (Real.le_sqrt (by norm_num) ?_).mpr ?_
    · exact add_nonneg (by norm_num) (Real.sqrtTwoAddSeries_zero_nonneg _)
    · have hsq : (1.9999999999640945883545 : ℝ) ^ 2 ≤ 2 + (1.9999999998563783534195 : ℝ) := by norm_num
      linarith [h17]
  exact h18
#print series18_lower
#print axioms series18_lower

/-- La chaine des series au rang 18, borne haute. -/
theorem series18_upper : Real.sqrtTwoAddSeries 0 18 ≤ (1.9999999999640945883546 : ℝ) := by
  have g0 : Real.sqrtTwoAddSeries 0 0 ≤ (0 : ℝ) :=
    le_of_eq (Real.sqrtTwoAddSeries_zero 0)
  have g1 : Real.sqrtTwoAddSeries 0 1 ≤ (1.4142135623730950488017 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (0 + 1) ≤ (1.4142135623730950488017 : ℝ)
    rw [sqrtTwoAddSeries_step, Real.sqrtTwoAddSeries_zero]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have g2 : Real.sqrtTwoAddSeries 0 2 ≤ (1.8477590650225735122564 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (1 + 1) ≤ (1.8477590650225735122564 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.4142135623730950488017 : ℝ) ≤ (1.8477590650225735122564 : ℝ) ^ 2 := by norm_num
    linarith [g1]
  have g3 : Real.sqrtTwoAddSeries 0 3 ≤ (1.9615705608064608982524 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (2 + 1) ≤ (1.9615705608064608982524 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.8477590650225735122564 : ℝ) ≤ (1.9615705608064608982524 : ℝ) ^ 2 := by norm_num
    linarith [g2]
  have g4 : Real.sqrtTwoAddSeries 0 4 ≤ (1.9903694533443937724897 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (3 + 1) ≤ (1.9903694533443937724897 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9615705608064608982524 : ℝ) ≤ (1.9903694533443937724897 : ℝ) ^ 2 := by norm_num
    linarith [g3]
  have g5 : Real.sqrtTwoAddSeries 0 5 ≤ (1.9975909124103447854296 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (4 + 1) ≤ (1.9975909124103447854296 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9903694533443937724897 : ℝ) ≤ (1.9975909124103447854296 : ℝ) ^ 2 := by norm_num
    linarith [g4]
  have g6 : Real.sqrtTwoAddSeries 0 6 ≤ (1.9993976373924084402316 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (5 + 1) ≤ (1.9993976373924084402316 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9975909124103447854296 : ℝ) ≤ (1.9993976373924084402316 : ℝ) ^ 2 := by norm_num
    linarith [g5]
  have g7 : Real.sqrtTwoAddSeries 0 7 ≤ (1.9998494036782890818434 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (6 + 1) ≤ (1.9998494036782890818434 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9993976373924084402316 : ℝ) ≤ (1.9998494036782890818434 : ℝ) ^ 2 := by norm_num
    linarith [g6]
  have g8 : Real.sqrtTwoAddSeries 0 8 ≤ (1.9999623505652022853141 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (7 + 1) ≤ (1.9999623505652022853141 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9998494036782890818434 : ℝ) ≤ (1.9999623505652022853141 : ℝ) ^ 2 := by norm_num
    linarith [g7]
  have g9 : Real.sqrtTwoAddSeries 0 9 ≤ (1.9999905876191523430232 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (8 + 1) ≤ (1.9999905876191523430232 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999623505652022853141 : ℝ) ≤ (1.9999905876191523430232 : ℝ) ^ 2 := by norm_num
    linarith [g8]
  have g10 : Real.sqrtTwoAddSeries 0 10 ≤ (1.9999976469034038198581 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (9 + 1) ≤ (1.9999976469034038198581 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999905876191523430232 : ℝ) ≤ (1.9999976469034038198581 : ℝ) ^ 2 := by norm_num
    linarith [g9]
  have g11 : Real.sqrtTwoAddSeries 0 11 ≤ (1.9999994117257644383205 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (10 + 1) ≤ (1.9999994117257644383205 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999976469034038198581 : ℝ) ≤ (1.9999994117257644383205 : ℝ) ^ 2 := by norm_num
    linarith [g10]
  have g12 : Real.sqrtTwoAddSeries 0 12 ≤ (1.9999998529314357022895 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (11 + 1) ≤ (1.9999998529314357022895 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999994117257644383205 : ℝ) ≤ (1.9999998529314357022895 : ℝ) ^ 2 := by norm_num
    linarith [g11]
  have g13 : Real.sqrtTwoAddSeries 0 13 ≤ (1.9999999632328585876168 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (12 + 1) ≤ (1.9999999632328585876168 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999998529314357022895 : ℝ) ≤ (1.9999999632328585876168 : ℝ) ^ 2 := by norm_num
    linarith [g12]
  have g14 : Real.sqrtTwoAddSeries 0 14 ≤ (1.9999999908082146257820 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (13 + 1) ≤ (1.9999999908082146257820 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999999632328585876168 : ℝ) ≤ (1.9999999908082146257820 : ℝ) ^ 2 := by norm_num
    linarith [g13]
  have g15 : Real.sqrtTwoAddSeries 0 15 ≤ (1.9999999977020536551254 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (14 + 1) ≤ (1.9999999977020536551254 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999999908082146257820 : ℝ) ≤ (1.9999999977020536551254 : ℝ) ^ 2 := by norm_num
    linarith [g14]
  have g16 : Real.sqrtTwoAddSeries 0 16 ≤ (1.9999999994255134136989 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (15 + 1) ≤ (1.9999999994255134136989 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999999977020536551254 : ℝ) ≤ (1.9999999994255134136989 : ℝ) ^ 2 := by norm_num
    linarith [g15]
  have g17 : Real.sqrtTwoAddSeries 0 17 ≤ (1.9999999998563783534196 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (16 + 1) ≤ (1.9999999998563783534196 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999999994255134136989 : ℝ) ≤ (1.9999999998563783534196 : ℝ) ^ 2 := by norm_num
    linarith [g16]
  have g18 : Real.sqrtTwoAddSeries 0 18 ≤ (1.9999999999640945883546 : ℝ) := by
    show Real.sqrtTwoAddSeries 0 (17 + 1) ≤ (1.9999999999640945883546 : ℝ)
    rw [sqrtTwoAddSeries_step]
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) + (1.9999999998563783534196 : ℝ) ≤ (1.9999999999640945883546 : ℝ) ^ 2 := by norm_num
    linarith [g17]
  exact g18
#print series18_upper
#print axioms series18_upper

/-- La borne basse de pi au rang 18, en rationnel explicite. -/
theorem pi_gt_18 : (2 : ℝ) ^ 19 * 0.000005992112452666 < π := by
  have ha : (0.000005992112452666 : ℝ) ≤ Real.sqrt (2 - (1.9999999999640945883546 : ℝ)) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hle : Real.sqrt (2 - (1.9999999999640945883546 : ℝ))
      ≤ Real.sqrt (2 - Real.sqrtTwoAddSeries 0 18) :=
    Real.sqrt_le_sqrt (by linarith [series18_upper])
  calc (2 : ℝ) ^ 19 * 0.000005992112452666 ≤ (2 : ℝ) ^ 19 * Real.sqrt (2 - Real.sqrtTwoAddSeries 0 18) :=
        mul_le_mul_of_nonneg_left (le_trans ha hle) (by norm_num)
    _ < π := Real.pi_gt_sqrtTwoAddSeries 18
#print pi_gt_18
#print axioms pi_gt_18

/-- La borne haute de pi au rang 18, en rationnel explicite. -/
theorem pi_lt_18 : π < (2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18 := by
  have hb : Real.sqrt (2 - Real.sqrtTwoAddSeries 0 18) ≤ (0.000005992112452675 : ℝ) := by
    refine (Real.sqrt_le_left (by norm_num)).mpr ?_
    have hsq : (2 : ℝ) - (1.9999999999640945883545 : ℝ) ≤ (0.000005992112452675 : ℝ) ^ 2 := by norm_num
    linarith [series18_lower]
  calc π < (2 : ℝ) ^ 19 * Real.sqrt (2 - Real.sqrtTwoAddSeries 0 18) + 1 / 4 ^ 18 :=
        Real.pi_lt_sqrtTwoAddSeries 18
    _ ≤ (2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hb (by norm_num)) _
#print pi_lt_18
#print axioms pi_lt_18

/-- L encadrement fin de sqrt 5, borne basse, sur la
grille 1 / 10^13, par elevation au carre. -/
theorem sqrt_five_gt_fine : (2.2360679774997 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
#print sqrt_five_gt_fine
#print axioms sqrt_five_gt_fine

/-- L encadrement fin de sqrt 5, borne haute. -/
theorem sqrt_five_lt_fine : Real.sqrt 5 < (2.2360679774998 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
#print sqrt_five_lt_fine
#print axioms sqrt_five_lt_fine

/-- L encadrement fin de la reduite, en ses deux cotes :
29 / 51110 - 1 / 10^11 < gapDelta < 29 / 51110 + 1 / 10^11. -/
theorem gap_bounds :
    (29 : ℝ) / 51110 - 1 / 10 ^ 11 < gapDelta ∧
    gapDelta < (29 : ℝ) / 51110 + 1 / 10 ^ 11 := by
  have hpi2 : (0 : ℝ) < π ^ 2 := pow_pos Real.pi_pos 2
  have hLpos : (0 : ℝ) < (2 : ℝ) ^ 19 * 0.000005992112452666 := by positivity
  have hUpos : (0 : ℝ) < (2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18 := by positivity
  have hb1 : (0 : ℝ) < 100 * π ^ 2 := mul_pos (by norm_num) hpi2
  have hb2 : (0 : ℝ) < 100 * ((2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hUpos 2)
  have hb3 : (0 : ℝ) < 100 * ((2 : ℝ) ^ 19 * 0.000005992112452666) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hLpos 2)
  have hL2 : ((2 : ℝ) ^ 19 * 0.000005992112452666) ^ 2 < π ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_lt_mul pi_gt_18 (le_of_lt pi_gt_18) hLpos (le_of_lt Real.pi_pos)
  have hU2 : π ^ 2 < ((2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_lt_mul pi_lt_18 (le_of_lt pi_lt_18) Real.pi_pos (le_of_lt hUpos)
  have hP_lo : (7 : ℝ) / 30 - 2.2360679774998 / 4 < 7 / 30 - Real.sqrt 5 / 4 := by
    linarith [sqrt_five_lt_fine]
  have hP_hi : (7 : ℝ) / 30 - Real.sqrt 5 / 4 < 7 / 30 - 2.2360679774997 / 4 := by
    linarith [sqrt_five_gt_fine]
  have hM_lo : (161 : ℝ) + 72 * 2.2360679774997 < 161 + 72 * Real.sqrt 5 := by
    linarith [sqrt_five_gt_fine]
  have hM_hi : (161 : ℝ) + 72 * Real.sqrt 5 < 161 + 72 * 2.2360679774998 := by
    linarith [sqrt_five_lt_fine]
  have hQ_lo : (161 + 72 * 2.2360679774997) / (100 * ((2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18) ^ 2)
      < (161 + 72 * Real.sqrt 5) / (100 * π ^ 2) := by
    rw [div_lt_div_iff hb2 hb1]
    exact mul_lt_mul hM_lo (by linarith [hU2]) hb1 (by positivity)
  have hQ_hi : (161 + 72 * Real.sqrt 5) / (100 * π ^ 2)
      < (161 + 72 * 2.2360679774998) / (100 * ((2 : ℝ) ^ 19 * 0.000005992112452666) ^ 2) := by
    rw [div_lt_div_iff hb1 hb3]
    exact mul_lt_mul hM_hi (by linarith [hL2]) hb3 (by positivity)
  have hcoefA : coefA = 7 / 30 - Real.sqrt 5 / 4 := rfl
  have hcoefB2 : coefB / π ^ 2 = (161 + 72 * Real.sqrt 5) / (100 * π ^ 2) := by
    show (phi ^ 12 / 100) / π ^ 2 = (161 + 72 * Real.sqrt 5) / (100 * π ^ 2)
    rw [div_div, phi_pow_twelve_closed]
  have hΔ : gapDelta = (7 / 30 - Real.sqrt 5 / 4) + (161 + 72 * Real.sqrt 5) / (100 * π ^ 2) := by
    rw [gap_eq_split, hcoefA, hcoefB2]
  have hfin_lo : (29 : ℝ) / 51110 - 1 / 10 ^ 11
      < (7 / 30 - 2.2360679774998 / 4) + (161 + 72 * 2.2360679774997) / (100 * ((2 : ℝ) ^ 19 * 0.000005992112452675 + 1 / 4 ^ 18) ^ 2) := by
    norm_num
  have hfin_hi : (7 / 30 - 2.2360679774997 / 4) + (161 + 72 * 2.2360679774998) / (100 * ((2 : ℝ) ^ 19 * 0.000005992112452666) ^ 2)
      < (29 : ℝ) / 51110 + 1 / 10 ^ 11 := by
    norm_num
  constructor
  · linarith [hΔ, hP_lo, hQ_lo, hfin_lo]
  · linarith [hΔ, hP_hi, hQ_hi, hfin_hi]
#print gap_bounds
#print axioms gap_bounds

/-- L encadrement fin de la reduite, en valeur absolue :
|gapDelta - 29 / 51110| < 1 / 10^11. -/
theorem gap_fine : |gapDelta - 29 / 51110| < 1 / 10 ^ 11 := by
  rw [abs_lt]
  constructor
  · have h := gap_bounds.1; linarith [h]
  · have h := gap_bounds.2; linarith [h]
#print gap_fine
#print axioms gap_fine

/-- L encadrement grossier, borne haute : gapDelta < 1 / 1762,
portee par la chaine des series en son siege propre. -/
theorem gap_lt_coarse : gapDelta < 1 / 1762 := by
  have h := gap_bounds.2
  have h2 : (29 : ℝ) / 51110 + 1 / 10 ^ 11 < 1 / 1762 := by norm_num
  linarith [h, h2]
#print gap_lt_coarse
#print axioms gap_lt_coarse

/-- L encadrement fin, en sa forme en X :
|sumX - (137 / 12 + 29 / 51110)| < 1 / 10^11. -/
theorem sumX_fine : |sumX - (137 / 12 + 29 / 51110)| < 1 / 10 ^ 11 := by
  have h : sumX - (137 / 12 + 29 / 51110) = gapDelta - 29 / 51110 := by
    show (term1 + term2 + term3) - (137 / 12 + 29 / 51110)
      = (term1 + term2 + term3 - 137 / 12) - 29 / 51110
    ring
  rw [h]; exact gap_fine
#print sumX_fine
#print axioms sumX_fine

end QuasiMath.PlatoPythagorasLSQ006GapForm_v1
