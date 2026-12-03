import TranslatedChordLevels

/-! Finite residue calculations for the fixed-direction reciprocity argument. -/
namespace ThreeCubesResearch.TranslatedChordBrauer
open TranslatedChordLevels

theorem represented_examples :
    cubes (-2 : ℤ) (-2) 3 = 11 ∧ cubes (2 : ℤ) 2 1 = 17 ∧
      cubes (8866128975287528 : ℤ) (-8778405442862239) (-2736111468807040) = 33 := by
  decide +kernel

def mulPair {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1-a.2*b.2)

def cubeRe {R : Type*} [CommRing R] (x y : R) : R := x^3-3*x*y^2+y^3
def cubeIm {R : Type*} [CommRing R] (x y : R) : R := 3*x*y*(x-y)

theorem cube_pair_components {R : Type*} [CommRing R] (x y : R) :
    mulPair (mulPair (x,y) (x,y)) (x,y) = (cubeRe x y, cubeIm x y) := by
  unfold mulPair cubeRe cubeIm
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem direction_character_eleven :
    let a : ZMod 11 × ZMod 11 := (7,5)
    let a2 := mulPair a a
    let a4 := mulPair a2 a2
    let a8 := mulPair a4 a4
    let a16 := mulPair a8 a8
    let a32 := mulPair a16 a16
    (76+81 : ZMod 11)*a.1=76 ∧ (76+81 : ZMod 11)*a.2=81 ∧
      mulPair a32 a8=(10,10) ∧ ((10,10) : ZMod 11 × ZMod 11)≠(1,0) := by
  decide +kernel

/-- Six projective rays containing the nonzero cubes of the inert quadratic algebra. -/
def cubeRay17 (x y : ZMod 17) : Prop :=
  x=0 ∨ y=0 ∨ y=x ∨ y=2*x ∨ y=9*x ∨ y=16*x

instance (x y : ZMod 17) : Decidable (cubeRay17 x y) := by
  unfold cubeRay17
  infer_instance

theorem cube_implies_ray17 : ∀ a b : ZMod 17,
    cubeRay17 (cubeRe a b) (cubeIm a b) := by decide +kernel

theorem no_three_neutral_rays17 : ∀ i : Fin 2, ∀ y z h : ZMod 17,
    let x : ZMod 17 := i.val
    (x≠0 ∨ y≠0) → cubes x y z=0 → quad x y z h=0 →
    let j := 11*B x y z-h
    ¬(cubeRay17 x y ∧ cubeRay17 (x+76*h) (y+81*h) ∧
        cubeRay17 (x+76*j) (y+81*j)) := by decide +kernel

theorem inverse17 : (11*144837 : ZMod 17)=1 := by decide +kernel

/-- (p,x,y,z,h,s,u,v), where the marked character is neutralized by the cube u+vω. -/
def seeds : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5,1,0,4,2,1,1,0),
  (13,1,0,10,11,1,1,0),
  (17,1,1,9,15,12,1,7),
  (23,1,7,1,9,22,1,8),
  (29,1,0,28,1,1,1,0),
  (31,1,0,6,11,1,1,0),
  (37,1,0,27,36,1,1,0),
  (41,1,3,15,2,8,1,15),
  (43,1,0,7,9,1,1,0),
  (47,1,0,46,11,1,1,0),
  (53,1,1,35,16,25,1,4),
  (59,1,0,58,6,1,1,0),
  (61,1,0,48,43,1,1,0),
  (67,1,0,66,11,1,1,0),
  (71,1,0,70,46,1,1,0),
  (73,1,0,65,69,1,1,0),
  (79,1,15,65,46,77,1,7),
  (83,1,0,82,18,1,1,0),
  (89,1,2,49,31,59,1,2),
  (97,1,0,36,79,1,1,0),
  (101,1,4,84,70,58,1,49),
  (103,1,0,57,52,1,1,0),
  (107,1,1,101,69,47,1,47),
  (109,1,0,46,18,1,1,0),
  (113,1,0,112,7,1,1,0),
  (127,1,0,126,99,1,1,0),
  (131,1,0,130,122,1,1,0),
  (137,1,2,118,55,91,1,2),
  (139,1,0,43,104,1,1,0),
  (149,1,0,148,14,1,1,0),
  (151,1,0,119,63,1,1,0),
  (157,1,0,13,101,1,1,0),
  (163,1,9,61,117,156,1,15),
  (167,1,7,57,119,81,1,10),
  (173,1,9,10,91,95,1,5),
  (179,1,2,118,20,119,1,2),
  (181,1,0,133,124,1,1,0),
  (191,1,2,179,65,127,1,2),
  (193,1,0,109,47,1,1,0),
  (197,1,0,196,105,1,1,0),
  (199,1,0,93,169,1,1,0),
  (211,1,0,15,40,1,1,0),
  (223,1,0,40,61,1,1,0),
  (227,1,2,94,142,151,1,2),
  (229,1,0,228,67,1,1,0),
  (233,1,1,141,106,67,1,56),
  (239,1,2,129,114,159,1,2),
  (241,1,0,226,139,1,1,0),
  (251,1,0,250,140,1,1,0),
  (257,1,8,1,123,19,1,9),
  (263,1,0,262,86,1,1,0),
  (269,1,0,268,212,1,1,0),
  (271,1,0,29,262,1,1,0),
  (277,1,6,95,195,43,1,32),
  (281,1,0,280,7,1,1,0),
  (283,1,0,45,50,1,1,0),
  (293,1,0,292,182,1,1,0),
  (307,1,0,290,42,1,1,0),
  (311,1,0,310,160,1,1,0),
  (313,1,0,99,87,1,1,0),
  (317,1,13,118,69,222,1,46),
  (331,1,0,300,235,1,1,0),
  (337,1,0,129,205,1,1,0),
  (347,1,2,37,184,231,1,2),
  (349,1,0,348,266,1,1,0),
  (353,1,0,352,40,1,1,0),
  (359,1,2,156,206,239,1,2),
  (367,1,2,263,347,122,1,2),
  (373,1,0,285,355,1,1,0),
  (379,1,0,328,262,1,1,0),
  (383,1,0,382,62,1,1,0),
  (389,1,9,109,227,317,1,86),
  (397,1,0,396,251,1,1,0),
  (401,1,2,215,222,267,1,2),
  (409,1,0,54,147,1,1,0),
  (419,1,6,45,348,258,1,155),
  (421,1,8,161,173,323,1,203),
  (431,1,1,359,248,158,1,268),
  (433,1,0,199,188,1,1,0),
  (439,1,0,268,259,1,1,0),
  (443,1,0,442,128,1,1,0),
  (449,1,0,448,347,1,1,0),
  (457,1,0,134,294,1,1,0),
  (461,1,0,460,91,1,1,0),
  (463,1,0,442,334,1,1,0),
  (467,1,1,381,292,451,1,89),
  (479,1,2,416,37,319,1,2),
  (487,1,0,486,442,1,1,0),
  (491,1,2,202,379,327,1,2),
  (499,1,0,498,129,1,1,0),
  (503,1,1,362,435,263,1,40),
  (509,1,0,508,126,1,1,0),
  (521,1,0,520,512,1,1,0),
  (523,1,0,61,296,1,1,0),
  (541,1,0,130,134,1,1,0),
  (547,1,0,507,247,1,1,0),
  (557,1,2,197,555,371,1,2),
  (563,1,10,5,313,449,1,8),
  (569,1,2,264,189,379,1,2),
  (571,1,13,108,56,246,1,147),
  (577,1,0,576,77,1,1,0),
  (587,1,7,185,203,330,1,33),
  (593,1,1,120,81,183,1,205),
  (599,1,0,598,173,1,1,0),
  (601,1,0,577,513,1,1,0),
  (607,1,0,211,540,1,1,0),
  (613,1,0,548,181,1,1,0),
  (617,1,0,616,470,1,1,0),
  (619,1,2,72,357,206,1,2)]

theorem seeds_correct : seeds.all (fun (p,x,y,z,h,s,u,v) =>
    decide (x<p ∧ y<p ∧ z<p ∧ 0<s ∧ s<p ∧ 0<x+y) &&
    cubes x y z%p == 0 && quad (x:ℤ) y z h%(p:ℤ) == 0 &&
    (B (x:ℤ) y z-2*144837*h)%(p:ℤ) != 0 &&
    ((u:ℤ)^2-u*v+(v:ℤ)^2)%(p:ℤ) != 0 &&
    ((x:ℤ)-s*cubeRe (u:ℤ) v)%(p:ℤ) == 0 &&
    ((y:ℤ)-s*cubeIm (u:ℤ) v)%(p:ℤ) == 0) = true := by decide +kernel

theorem small_primes_covered : ∀ p : Fin 626, 5≤p.val → p.val.Prime →
    144837%p.val≠0 → seeds.any (fun row => row.1 == p.val) = true := by decide +kernel

#print axioms represented_examples
#print axioms cube_pair_components
#print axioms direction_character_eleven
#print axioms cube_implies_ray17
#print axioms no_three_neutral_rays17
#print axioms inverse17
#print axioms seeds_correct
#print axioms small_primes_covered
end ThreeCubesResearch.TranslatedChordBrauer
