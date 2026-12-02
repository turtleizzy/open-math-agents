import LowDegreePolynomialObstruction
import Mathlib.Tactic.FinCases

namespace ThreeCubesResearch.DegreeFiveCenteredHorner

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def horner (cs : List ℤ) (z : ℚ) : ℚ := cs.foldl (fun (r : ℚ) (c : ℤ) => z*r+(c : ℚ)) 0

def zeroCoeffs : List ℤ := [
  2046980738154938499072,
  0,
  0,
  42118945229525483520,
  0,
  0,
  475631607437328384,
  0,
  0,
  -340315248033792,
  0,
  0,
  -18686287872,
  0,
  0,
  -59246336,
  0,
  0,
  29791]

private def zeroAt (i : Fin 19) : ℤ := zeroCoeffs[i.val]!

private def zeroMod (i : Fin 19) : ZMod 7 :=
  match i.val with
  | 0 => 5
  | 1 => 0
  | 2 => 0
  | 3 => 5
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 4
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 5
  | 16 => 0
  | 17 => 0
  | _ => 6

private theorem zeroCast (i : Fin 19) : (zeroAt i : ZMod 7) = zeroMod i := by
  fin_cases i <;> decide

private theorem zeroProjective : ∀ u v : ZMod 7, (u≠0 ∨ v≠0) →
    (∑ i : Fin 19, (zeroAt i : ZMod 7)*u^(18-i.val)*v^i.val) ≠ 0 := by
  simp_rw [zeroCast]
  decide

theorem zero_nonvanishing (z : ℚ) : horner zeroCoeffs z ≠ 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he := LowDegreePolynomialObstruction.no_rat_root_of_mod_prime (p:=7) (d:=18) zeroAt zeroProjective z
  convert he using 1
  simp [zeroAt,zeroCoeffs,horner,Fin.sum_univ_succ,List.foldl]
  ring

#print axioms zero_nonvanishing

def nonzeroCoeffs : List ℤ := [
  143511751745120473892176640606208,
  -21131267410289928819758032364765184,
  530529184246652488538727386714210304,
  -4400429065988587259641430390417129472,
  -235105289771967758176293190640836018176,
  -2057062119929078539580348369334215639040,
  16546876857971868014475474979763798409216,
  -30419423949709137382771194937629405609984,
  12998255404746507647593425593431914184704,
  3716026474064613854624870632272116580352,
  -1916943915813714135766673193142071590912,
  -397662729277633363185776784115891175424,
  58260942190427785711104687227561836544,
  -1025762602401236312361966876556263424,
  5373186707461065594337611524007936,
  -6281667907962011609841109836800,
  2010678530867877729839381875]

private def nonzeroAt (i : Fin 17) : ℤ := nonzeroCoeffs[i.val]!

private def nonzeroMod (i : Fin 17) : ZMod 7 :=
  match i.val with
  | 0 => 5
  | 1 => 6
  | 2 => 4
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | 6 => 5
  | 7 => 5
  | 8 => 4
  | 9 => 4
  | 10 => 0
  | 11 => 5
  | 12 => 2
  | 13 => 5
  | 14 => 0
  | 15 => 3
  | _ => 5

private theorem nonzeroCast (i : Fin 17) : (nonzeroAt i : ZMod 7) = nonzeroMod i := by
  fin_cases i <;> decide

private theorem nonzeroProjective : ∀ u v : ZMod 7, (u≠0 ∨ v≠0) →
    (∑ i : Fin 17, (nonzeroAt i : ZMod 7)*u^(16-i.val)*v^i.val) ≠ 0 := by
  simp_rw [nonzeroCast]
  decide

theorem nonzero_nonvanishing (z : ℚ) : horner nonzeroCoeffs z ≠ 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he := LowDegreePolynomialObstruction.no_rat_root_of_mod_prime (p:=7) (d:=16) nonzeroAt nonzeroProjective z
  convert he using 1
  simp [nonzeroAt,nonzeroCoeffs,horner,Fin.sum_univ_succ,List.foldl]
  ring

#print axioms nonzero_nonvanishing

end ThreeCubesResearch.DegreeFiveCenteredHorner
