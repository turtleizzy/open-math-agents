module
public import CubicCharacter
public import FactorCertificate
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Explicit local witnesses for the nine tangent denominator forms at 114.
The data are independently reproduced by tangent_families_114/verify.py. -/

namespace ThreeCubesResearch.SplitBadPrime114

open CubicCharacter FactorCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

@[expose] public def coefficients : Fin 9 → Fin 4 → ℤ :=
  ![![2405137389551, -10731365372628, 18403753149648, -11232521159616],
    ![10759340735, 54974102796, 108821137104, 63622366272],
    ![11938285, 158628654, 88813980, -5061130776],
    ![4879518631009, -62848478462796, 200411193582144, -187902081084096],
    ![4881831167, -17842612140, 20869218000, -3693168000],
    ![1024540604395, 27355822042500, 70637519718864, 50761886804928],
    ![20522427291450365, 173579770072731528, 5111306695264752576, 27171846602581022208],
    ![144383379151, -931992442344, 1952851758912, -1339906862592],
    ![2014303491700962206603, -11675915903111696785620, 31104108106650014729616, -16200907721039767444416]]

private structure Witness where
  prime : ℕ
  first : ℕ × ℕ
  second : ℕ × ℕ
  third : ℕ × ℕ

private def witnesses : Fin 9 → List Witness :=
  ![[⟨19, (1,0), (0,1), (1,1)⟩, ⟨457, (1,0), (0,1), (3,1)⟩, ⟨1153, (1,0), (0,1), (2,1)⟩, ⟨180259, (1,0), (0,1), (4,1)⟩],
    [⟨19, (1,0), (0,1), (1,1)⟩, ⟨61, (0,1), (1,1), (3,1)⟩, ⟨2731, (1,0), (0,1), (2,1)⟩, ⟨38053, (1,0), (1,1), (4,1)⟩],
    [⟨19, (1,0), (2,1), (5,1)⟩, ⟨139, (1,0), (0,1), (2,1)⟩],
    [⟨19, (1,0), (0,1), (2,1)⟩, ⟨409, (0,1), (1,1), (3,1)⟩, ⟨56401, (1,0), (0,1), (2,1)⟩, ⟨1813639, (1,0), (0,1), (1,1)⟩],
    [⟨19, (1,0), (0,1), (1,1)⟩, ⟨79, (1,0), (0,1), (3,1)⟩, ⟨337, (1,0), (0,1), (2,1)⟩, ⟨457, (1,0), (0,1), (2,1)⟩, ⟨1423, (1,0), (0,1), (5,1)⟩, ⟨3571, (1,0), (1,1), (2,1)⟩, ⟨57781, (1,0), (1,1), (2,1)⟩],
    [⟨19, (0,1), (2,1), (7,1)⟩, ⟨337, (0,1), (1,1), (6,1)⟩, ⟨100699, (1,0), (0,1), (5,1)⟩],
    [⟨19, (1,0), (0,1), (3,1)⟩, ⟨457, (1,0), (3,1), (5,1)⟩, ⟨607, (1,0), (0,1), (1,1)⟩, ⟨3364141153, (1,0), (1,1), (8,1)⟩],
    [⟨19, (1,0), (0,1), (4,1)⟩, ⟨29641, (1,0), (0,1), (4,1)⟩],
    [⟨19, (1,0), (0,1), (2,1)⟩, ⟨1789, (1,0), (0,1), (1,1)⟩, ⟨2713, (1,0), (0,1), (3,1)⟩, ⟨4153, (1,0), (0,1), (1,1)⟩, ⟨544785052865737, (1,0), (0,1), (2,1)⟩]]

@[expose] public def rows : Fin 9 → List ℕ :=
  ![[19, 457, 1153, 180259],
    [19, 61, 2731, 38053],
    [19, 139],
    [19, 409, 56401, 1813639],
    [19, 79, 337, 457, 1423, 3571, 57781],
    [19, 337, 100699],
    [19, 457, 607, 3364141153],
    [19, 29641],
    [19, 1789, 2713, 4153, 544785052865737]]

private theorem names (i : Fin 9) : (witnesses i).map Witness.prime=rows i := by
  fin_cases i <;> decide +kernel

private def point (p : ℕ) (a : ℕ × ℕ) : ZMod p × ZMod p := (a.1,a.2)

private def tested (f : Fin 4 → ℤ) (r : Witness) : Bool :=
  let p:=r.prime
  let k:=(p-1)/3
  decide (3*k=p-1 ∧ Tests f k (point p r.first) (point p r.second) (point p r.third))

private theorem validated (i : Fin 9) : (witnesses i).all (tested (coefficients i))=true := by
  fin_cases i <;> decide +kernel

public theorem covers_of_mem {i : Fin 9} {p : ℕ} [Fact p.Prime]
    (h : p∈rows i) : Covers (coefficients i) p := by
  rw [← names] at h
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
  have htest := List.all_eq_true.mp (validated i) r hm
  have he : 3*((r.prime-1)/3)=r.prime-1 ∧
      Tests (coefficients i) ((r.prime-1)/3)
        (point r.prime r.first) (point r.prime r.second) (point r.prime r.third) :=
    of_decide_eq_true htest
  exact covers_of_tests he.1 he.2

@[expose] public def discriminant (f : Fin 4 → ℤ) : ℤ :=
  f 1^2*f 2^2-4*f 0*f 2^3-4*f 1^3*f 3-27*f 0^2*f 3^2+18*f 0*f 1*f 2*f 3

private def factors : Fin 9 → List (ℕ × ℕ) :=
  ![[(2,18), (3,12), (5,2), (7,8), (19,1), (23,1), (353,1), (457,1), (1153,1), (4133,1), (7253,1), (180259,1), (17653613,1)],
    [(2,30), (3,6), (7,2), (17,1), (19,1), (23,6), (41,1), (53,1), (59,1), (61,1), (599,1), (2731,1), (38053,1)],
    [(2,36), (3,6), (7,2), (11,2), (19,1), (29,1), (139,1), (149,1), (173,1), (6197,1), (9059,1)],
    [(2,12), (3,6), (7,4), (11,2), (19,1), (257,6), (409,1), (2819,1), (56401,1), (1813639,1), (229443479,1)],
    [(2,12), (3,12), (5,7), (7,2), (19,1), (23,1), (79,1), (337,1), (457,1), (821,1), (1423,1), (3571,1), (57781,1)],
    [(2,18), (3,30), (5,1), (7,2), (19,1), (71,1), (83,1), (167,1), (179,1), (337,1), (100699,1), (527207,1), (165729581,1)],
    [(2,24), (3,6), (5,1), (7,2), (19,1), (47,1), (131,1), (457,1), (607,1), (2129,6), (1452668801,1), (3364141153,1), (231254137967,1)],
    [(2,24), (3,6), (5,6), (7,2), (19,1), (89,1), (863,1), (21713,1), (29641,1), (80513,1), (50659319,1)],
    [(2,28), (3,6), (5,1), (7,2), (19,1), (23,7), (89,1), (521,6), (1789,1), (2713,1), (4153,1), (25997,1), (46187,1), (623417,1), (642233,1), (544785052865737,1)]]

private theorem exact_factors (i : Fin 9) :
    (discriminant (coefficients i)).natAbs=product (factors i) := by
  fin_cases i <;> decide +kernel

private theorem exact_rows (i : Fin 9) :
    ((factors i).map Prod.fst).filter (fun q => decide (q%3=1 ∧ q≠7))=rows i := by
  fin_cases i <;> decide +kernel

private theorem prime_2 : Nat.Prime 2 := by decide +kernel
private theorem prime_3 : Nat.Prime 3 := by decide +kernel
private theorem prime_5 : Nat.Prime 5 := by decide +kernel
private theorem prime_7 : Nat.Prime 7 := by decide +kernel
private theorem prime_11 : Nat.Prime 11 := by decide +kernel
private theorem prime_13 : Nat.Prime 13 := by decide +kernel
private theorem prime_17 : Nat.Prime 17 := by decide +kernel
private theorem prime_19 : Nat.Prime 19 := by decide +kernel
private theorem prime_23 : Nat.Prime 23 := by decide +kernel
private theorem prime_29 : Nat.Prime 29 := by decide +kernel
private theorem prime_31 : Nat.Prime 31 :=
  prime_of_certificate 31 3 [(2,1), (3,1), (5,1)]
    ⟨prime_2, prime_3, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_37 : Nat.Prime 37 :=
  prime_of_certificate 37 2 [(2,2), (3,2)]
    ⟨prime_2, prime_3, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_41 : Nat.Prime 41 :=
  prime_of_certificate 41 6 [(2,3), (5,1)]
    ⟨prime_2, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_43 : Nat.Prime 43 :=
  prime_of_certificate 43 3 [(2,1), (3,1), (7,1)]
    ⟨prime_2, prime_3, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_47 : Nat.Prime 47 :=
  prime_of_certificate 47 5 [(2,1), (23,1)]
    ⟨prime_2, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_53 : Nat.Prime 53 :=
  prime_of_certificate 53 2 [(2,2), (13,1)]
    ⟨prime_2, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_59 : Nat.Prime 59 :=
  prime_of_certificate 59 2 [(2,1), (29,1)]
    ⟨prime_2, prime_29, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_61 : Nat.Prime 61 :=
  prime_of_certificate 61 2 [(2,2), (3,1), (5,1)]
    ⟨prime_2, prime_3, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_67 : Nat.Prime 67 :=
  prime_of_certificate 67 2 [(2,1), (3,1), (11,1)]
    ⟨prime_2, prime_3, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_71 : Nat.Prime 71 :=
  prime_of_certificate 71 7 [(2,1), (5,1), (7,1)]
    ⟨prime_2, prime_5, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_73 : Nat.Prime 73 :=
  prime_of_certificate 73 5 [(2,3), (3,2)]
    ⟨prime_2, prime_3, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_79 : Nat.Prime 79 :=
  prime_of_certificate 79 3 [(2,1), (3,1), (13,1)]
    ⟨prime_2, prime_3, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_83 : Nat.Prime 83 :=
  prime_of_certificate 83 2 [(2,1), (41,1)]
    ⟨prime_2, prime_41, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_89 : Nat.Prime 89 :=
  prime_of_certificate 89 3 [(2,3), (11,1)]
    ⟨prime_2, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_97 : Nat.Prime 97 :=
  prime_of_certificate 97 5 [(2,5), (3,1)]
    ⟨prime_2, prime_3, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_101 : Nat.Prime 101 :=
  prime_of_certificate 101 2 [(2,2), (5,2)]
    ⟨prime_2, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_107 : Nat.Prime 107 :=
  prime_of_certificate 107 2 [(2,1), (53,1)]
    ⟨prime_2, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_113 : Nat.Prime 113 :=
  prime_of_certificate 113 3 [(2,4), (7,1)]
    ⟨prime_2, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_131 : Nat.Prime 131 :=
  prime_of_certificate 131 2 [(2,1), (5,1), (13,1)]
    ⟨prime_2, prime_5, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_137 : Nat.Prime 137 :=
  prime_of_certificate 137 3 [(2,3), (17,1)]
    ⟨prime_2, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_139 : Nat.Prime 139 :=
  prime_of_certificate 139 2 [(2,1), (3,1), (23,1)]
    ⟨prime_2, prime_3, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_149 : Nat.Prime 149 :=
  prime_of_certificate 149 2 [(2,2), (37,1)]
    ⟨prime_2, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_151 : Nat.Prime 151 :=
  prime_of_certificate 151 6 [(2,1), (3,1), (5,2)]
    ⟨prime_2, prime_3, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_157 : Nat.Prime 157 :=
  prime_of_certificate 157 5 [(2,2), (3,1), (13,1)]
    ⟨prime_2, prime_3, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_167 : Nat.Prime 167 :=
  prime_of_certificate 167 5 [(2,1), (83,1)]
    ⟨prime_2, prime_83, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_173 : Nat.Prime 173 :=
  prime_of_certificate 173 2 [(2,2), (43,1)]
    ⟨prime_2, prime_43, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_179 : Nat.Prime 179 :=
  prime_of_certificate 179 2 [(2,1), (89,1)]
    ⟨prime_2, prime_89, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_181 : Nat.Prime 181 :=
  prime_of_certificate 181 2 [(2,2), (3,2), (5,1)]
    ⟨prime_2, prime_3, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_191 : Nat.Prime 191 :=
  prime_of_certificate 191 19 [(2,1), (5,1), (19,1)]
    ⟨prime_2, prime_5, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_197 : Nat.Prime 197 :=
  prime_of_certificate 197 2 [(2,2), (7,2)]
    ⟨prime_2, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_257 : Nat.Prime 257 :=
  prime_of_certificate 257 3 [(2,8)]
    ⟨prime_2, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_263 : Nat.Prime 263 :=
  prime_of_certificate 263 5 [(2,1), (131,1)]
    ⟨prime_2, prime_131, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_337 : Nat.Prime 337 :=
  prime_of_certificate 337 10 [(2,4), (3,1), (7,1)]
    ⟨prime_2, prime_3, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_353 : Nat.Prime 353 :=
  prime_of_certificate 353 3 [(2,5), (11,1)]
    ⟨prime_2, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_409 : Nat.Prime 409 :=
  prime_of_certificate 409 21 [(2,3), (3,1), (17,1)]
    ⟨prime_2, prime_3, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_431 : Nat.Prime 431 :=
  prime_of_certificate 431 7 [(2,1), (5,1), (43,1)]
    ⟨prime_2, prime_5, prime_43, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_457 : Nat.Prime 457 :=
  prime_of_certificate 457 13 [(2,3), (3,1), (19,1)]
    ⟨prime_2, prime_3, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_521 : Nat.Prime 521 :=
  prime_of_certificate 521 3 [(2,3), (5,1), (13,1)]
    ⟨prime_2, prime_5, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_523 : Nat.Prime 523 :=
  prime_of_certificate 523 2 [(2,1), (3,2), (29,1)]
    ⟨prime_2, prime_3, prime_29, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_599 : Nat.Prime 599 :=
  prime_of_certificate 599 7 [(2,1), (13,1), (23,1)]
    ⟨prime_2, prime_13, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_607 : Nat.Prime 607 :=
  prime_of_certificate 607 3 [(2,1), (3,1), (101,1)]
    ⟨prime_2, prime_3, prime_101, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_647 : Nat.Prime 647 :=
  prime_of_certificate 647 5 [(2,1), (17,1), (19,1)]
    ⟨prime_2, prime_17, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_787 : Nat.Prime 787 :=
  prime_of_certificate 787 2 [(2,1), (3,1), (131,1)]
    ⟨prime_2, prime_3, prime_131, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_821 : Nat.Prime 821 :=
  prime_of_certificate 821 2 [(2,2), (5,1), (41,1)]
    ⟨prime_2, prime_5, prime_41, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_823 : Nat.Prime 823 :=
  prime_of_certificate 823 3 [(2,1), (3,1), (137,1)]
    ⟨prime_2, prime_3, prime_137, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_863 : Nat.Prime 863 :=
  prime_of_certificate 863 5 [(2,1), (431,1)]
    ⟨prime_2, prime_431, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1033 : Nat.Prime 1033 :=
  prime_of_certificate 1033 5 [(2,3), (3,1), (43,1)]
    ⟨prime_2, prime_3, prime_43, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1153 : Nat.Prime 1153 :=
  prime_of_certificate 1153 5 [(2,7), (3,2)]
    ⟨prime_2, prime_3, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1291 : Nat.Prime 1291 :=
  prime_of_certificate 1291 2 [(2,1), (3,1), (5,1), (43,1)]
    ⟨prime_2, prime_3, prime_5, prime_43, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1409 : Nat.Prime 1409 :=
  prime_of_certificate 1409 3 [(2,7), (11,1)]
    ⟨prime_2, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1423 : Nat.Prime 1423 :=
  prime_of_certificate 1423 3 [(2,1), (3,2), (79,1)]
    ⟨prime_2, prime_3, prime_79, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1549 : Nat.Prime 1549 :=
  prime_of_certificate 1549 2 [(2,2), (3,2), (43,1)]
    ⟨prime_2, prime_3, prime_43, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1789 : Nat.Prime 1789 :=
  prime_of_certificate 1789 6 [(2,2), (3,1), (149,1)]
    ⟨prime_2, prime_3, prime_149, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2129 : Nat.Prime 2129 :=
  prime_of_certificate 2129 3 [(2,4), (7,1), (19,1)]
    ⟨prime_2, prime_7, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2311 : Nat.Prime 2311 :=
  prime_of_certificate 2311 3 [(2,1), (3,1), (5,1), (7,1), (11,1)]
    ⟨prime_2, prime_3, prime_5, prime_7, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2713 : Nat.Prime 2713 :=
  prime_of_certificate 2713 5 [(2,3), (3,1), (113,1)]
    ⟨prime_2, prime_3, prime_113, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2731 : Nat.Prime 2731 :=
  prime_of_certificate 2731 3 [(2,1), (3,1), (5,1), (7,1), (13,1)]
    ⟨prime_2, prime_3, prime_5, prime_7, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2791 : Nat.Prime 2791 :=
  prime_of_certificate 2791 6 [(2,1), (3,2), (5,1), (31,1)]
    ⟨prime_2, prime_3, prime_5, prime_31, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2819 : Nat.Prime 2819 :=
  prime_of_certificate 2819 2 [(2,1), (1409,1)]
    ⟨prime_2, prime_1409, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2969 : Nat.Prime 2969 :=
  prime_of_certificate 2969 3 [(2,3), (7,1), (53,1)]
    ⟨prime_2, prime_7, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_3299 : Nat.Prime 3299 :=
  prime_of_certificate 3299 2 [(2,1), (17,1), (97,1)]
    ⟨prime_2, prime_17, prime_97, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_3571 : Nat.Prime 3571 :=
  prime_of_certificate 3571 2 [(2,1), (3,1), (5,1), (7,1), (17,1)]
    ⟨prime_2, prime_3, prime_5, prime_7, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_4133 : Nat.Prime 4133 :=
  prime_of_certificate 4133 2 [(2,2), (1033,1)]
    ⟨prime_2, prime_1033, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_4153 : Nat.Prime 4153 :=
  prime_of_certificate 4153 5 [(2,3), (3,1), (173,1)]
    ⟨prime_2, prime_3, prime_173, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_4723 : Nat.Prime 4723 :=
  prime_of_certificate 4723 2 [(2,1), (3,1), (787,1)]
    ⟨prime_2, prime_3, prime_787, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_6197 : Nat.Prime 6197 :=
  prime_of_certificate 6197 2 [(2,2), (1549,1)]
    ⟨prime_2, prime_1549, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_7253 : Nat.Prime 7253 :=
  prime_of_certificate 7253 2 [(2,2), (7,2), (37,1)]
    ⟨prime_2, prime_7, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_9059 : Nat.Prime 9059 :=
  prime_of_certificate 9059 2 [(2,1), (7,1), (647,1)]
    ⟨prime_2, prime_7, prime_647, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_21713 : Nat.Prime 21713 :=
  prime_of_certificate 21713 3 [(2,4), (23,1), (59,1)]
    ⟨prime_2, prime_23, prime_59, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_25997 : Nat.Prime 25997 :=
  prime_of_certificate 25997 2 [(2,2), (67,1), (97,1)]
    ⟨prime_2, prime_67, prime_97, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_26251 : Nat.Prime 26251 :=
  prime_of_certificate 26251 2 [(2,1), (3,1), (5,4), (7,1)]
    ⟨prime_2, prime_3, prime_5, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_29641 : Nat.Prime 29641 :=
  prime_of_certificate 29641 7 [(2,3), (3,1), (5,1), (13,1), (19,1)]
    ⟨prime_2, prime_3, prime_5, prime_13, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_38053 : Nat.Prime 38053 :=
  prime_of_certificate 38053 5 [(2,2), (3,2), (7,1), (151,1)]
    ⟨prime_2, prime_3, prime_7, prime_151, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_41269 : Nat.Prime 41269 :=
  prime_of_certificate 41269 2 [(2,2), (3,1), (19,1), (181,1)]
    ⟨prime_2, prime_3, prime_19, prime_181, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_46187 : Nat.Prime 46187 :=
  prime_of_certificate 46187 2 [(2,1), (7,1), (3299,1)]
    ⟨prime_2, prime_7, prime_3299, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_54319 : Nat.Prime 54319 :=
  prime_of_certificate 54319 3 [(2,1), (3,1), (11,1), (823,1)]
    ⟨prime_2, prime_3, prime_11, prime_823, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_56401 : Nat.Prime 56401 :=
  prime_of_certificate 56401 13 [(2,4), (3,1), (5,2), (47,1)]
    ⟨prime_2, prime_3, prime_5, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_57781 : Nat.Prime 57781 :=
  prime_of_certificate 57781 6 [(2,2), (3,3), (5,1), (107,1)]
    ⟨prime_2, prime_3, prime_5, prime_107, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_80279 : Nat.Prime 80279 :=
  prime_of_certificate 80279 11 [(2,1), (11,1), (41,1), (89,1)]
    ⟨prime_2, prime_11, prime_41, prime_89, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_80513 : Nat.Prime 80513 :=
  prime_of_certificate 80513 3 [(2,7), (17,1), (37,1)]
    ⟨prime_2, prime_17, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_100699 : Nat.Prime 100699 :=
  prime_of_certificate 100699 2 [(2,1), (3,1), (13,1), (1291,1)]
    ⟨prime_2, prime_3, prime_13, prime_1291, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_180259 : Nat.Prime 180259 :=
  prime_of_certificate 180259 2 [(2,1), (3,1), (13,1), (2311,1)]
    ⟨prime_2, prime_3, prime_13, prime_2311, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_302273 : Nat.Prime 302273 :=
  prime_of_certificate 302273 3 [(2,6), (4723,1)]
    ⟨prime_2, prime_4723, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_335689 : Nat.Prime 335689 :=
  prime_of_certificate 335689 11 [(2,3), (3,1), (71,1), (197,1)]
    ⟨prime_2, prime_3, prime_71, prime_197, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_527207 : Nat.Prime 527207 :=
  prime_of_certificate 527207 5 [(2,1), (23,1), (73,1), (157,1)]
    ⟨prime_2, prime_23, prime_73, prime_157, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_623417 : Nat.Prime 623417 :=
  prime_of_certificate 623417 3 [(2,3), (149,1), (523,1)]
    ⟨prime_2, prime_149, prime_523, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_642233 : Nat.Prime 642233 :=
  prime_of_certificate 642233 3 [(2,3), (80279,1)]
    ⟨prime_2, prime_80279, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1813639 : Nat.Prime 1813639 :=
  prime_of_certificate 1813639 3 [(2,1), (3,1), (302273,1)]
    ⟨prime_2, prime_3, prime_302273, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_2061361 : Nat.Prime 2061361 :=
  prime_of_certificate 2061361 29 [(2,4), (3,2), (5,1), (7,1), (409,1)]
    ⟨prime_2, prime_3, prime_5, prime_7, prime_409, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_10429249 : Nat.Prime 10429249 :=
  prime_of_certificate 10429249 7 [(2,6), (3,1), (54319,1)]
    ⟨prime_2, prime_3, prime_54319, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_12664829 : Nat.Prime 12664829 :=
  prime_of_certificate 12664829 2 [(2,2), (11,2), (137,1), (191,1)]
    ⟨prime_2, prime_11, prime_137, prime_191, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_17653613 : Nat.Prime 17653613 :=
  prime_of_certificate 17653613 2 [(2,2), (97,1), (173,1), (263,1)]
    ⟨prime_2, prime_97, prime_173, prime_263, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_25329659 : Nat.Prime 25329659 :=
  prime_of_certificate 25329659 2 [(2,1), (12664829,1)]
    ⟨prime_2, prime_12664829, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_50659319 : Nat.Prime 50659319 :=
  prime_of_certificate 50659319 7 [(2,1), (25329659,1)]
    ⟨prime_2, prime_25329659, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_165729581 : Nat.Prime 165729581 :=
  prime_of_certificate 165729581 2 [(2,2), (5,1), (2791,1), (2969,1)]
    ⟨prime_2, prime_5, prime_2791, prime_2969, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_229443479 : Nat.Prime 229443479 :=
  prime_of_certificate 229443479 11 [(2,1), (11,1), (10429249,1)]
    ⟨prime_2, prime_11, prime_10429249, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_1452668801 : Nat.Prime 1452668801 :=
  prime_of_certificate 1452668801 6 [(2,7), (5,2), (11,1), (41269,1)]
    ⟨prime_2, prime_5, prime_11, prime_41269, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_3364141153 : Nat.Prime 3364141153 :=
  prime_of_certificate 3364141153 10 [(2,5), (3,1), (17,1), (2061361,1)]
    ⟨prime_2, prime_3, prime_17, prime_2061361, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_231254137967 : Nat.Prime 231254137967 :=
  prime_of_certificate 231254137967 5 [(2,1), (53,1), (67,1), (97,1), (335689,1)]
    ⟨prime_2, prime_53, prime_67, prime_97, prime_335689, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_22699377202739 : Nat.Prime 22699377202739 :=
  prime_of_certificate 22699377202739 2 [(2,1), (17,1), (19,1), (29,1), (101,1), (457,1), (26251,1)]
    ⟨prime_2, prime_17, prime_19, prime_29, prime_101, prime_457, prime_26251, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem prime_544785052865737 : Nat.Prime 544785052865737 :=
  prime_of_certificate 544785052865737 5 [(2,3), (3,1), (22699377202739,1)]
    ⟨prime_2, prime_3, prime_22699377202739, trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem all_prime (i : Fin 9) : AllPrime (factors i) := by
  fin_cases i
  · exact ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_23, prime_353, prime_457, prime_1153, prime_4133, prime_7253, prime_180259, prime_17653613, trivial⟩
  · exact ⟨prime_2, prime_3, prime_7, prime_17, prime_19, prime_23, prime_41, prime_53, prime_59, prime_61, prime_599, prime_2731, prime_38053, trivial⟩
  · exact ⟨prime_2, prime_3, prime_7, prime_11, prime_19, prime_29, prime_139, prime_149, prime_173, prime_6197, prime_9059, trivial⟩
  · exact ⟨prime_2, prime_3, prime_7, prime_11, prime_19, prime_257, prime_409, prime_2819, prime_56401, prime_1813639, prime_229443479, trivial⟩
  · exact ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_23, prime_79, prime_337, prime_457, prime_821, prime_1423, prime_3571, prime_57781, trivial⟩
  · exact ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_71, prime_83, prime_167, prime_179, prime_337, prime_100699, prime_527207, prime_165729581, trivial⟩
  · exact ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_47, prime_131, prime_457, prime_607, prime_2129, prime_1452668801, prime_3364141153, prime_231254137967, trivial⟩
  · exact ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_89, prime_863, prime_21713, prime_29641, prime_80513, prime_50659319, trivial⟩
  · exact ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_23, prime_89, prime_521, prime_1789, prime_2713, prime_4153, prime_25997, prime_46187, prime_623417, prime_642233, prime_544785052865737, trivial⟩

public theorem mem_of_dvd_discriminant {i : Fin 9} {p : ℕ} (hp : p.Prime) (hmod : p%3=1)
    (h7 : p≠7) (hd : p∣(discriminant (coefficients i)).natAbs) : p∈rows i := by
  rw [exact_factors] at hd
  rw [← exact_rows]
  exact List.mem_filter.mpr ⟨mem_of_dvd hp (all_prime i) hd,decide_eq_true ⟨hmod,h7⟩⟩

end ThreeCubesResearch.SplitBadPrime114
