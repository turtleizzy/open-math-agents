import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic certificates for four rational planes which delete a power of three. -/
namespace ThreeCubesResearch.Dec26DescentThreeSwitch

structure Row where
  i : ℤ
  j : ℤ
  c : ℤ
  v2 : ℕ
  unit2 : ℤ
  v3 : ℕ
  unit3 : ℤ
  inert : ℤ
  splitPart : ℤ
  witness : ℤ
  splitMod4 : ℤ

def rowA : Row := ⟨-11,5,2,9,3,3,1,1,127,19,3⟩
def rowB : Row := ⟨-103,-101,7,4,1,3,1,1,1413455323,749693403,3⟩
def rowC : Row :=
  ⟨-1829075988519217,-63165644387119,322751787945963,4,1,6,8,17^3*71,
   116418429874551565203821862830791299456739019766385938212861600199663341971492777,
   104009697144308105891095920509624636462615440931362668302353291784539280183888898,1⟩
def rowD : Row :=
  ⟨33230375,38890151,4953732,12,3,6,8,17^3*71,
   11868392236796189809672873975463971,1431253940752019921667849720013086,3⟩

def coeff (r : Row) : ℤ := -432*(r.c^3+4*r.j^3)*r.c^3

def Valid (r : Row) : Prop :=
  3^6*r.c^3+4*r.i^3=r.c^3+4*r.j^3 ∧ 0<r.c ∧
  Int.gcd (3*r.c) r.i=1 ∧ Int.gcd r.c r.j=1 ∧
  (coeff r/2^r.v2)%4=r.unit2 ∧ (coeff r/3^r.v3)%9=r.unit3 ∧
  |coeff r|=2^r.v2*3^r.v3*r.inert*r.splitPart ∧
  0<r.splitPart ∧ r.splitPart%2=1 ∧ r.splitPart%3=1 ∧
  r.splitPart%4=r.splitMod4 ∧ (r.witness^2+r.witness+1)%r.splitPart=0

theorem certificates : Valid rowA ∧ Valid rowB ∧ Valid rowC ∧ Valid rowD := by
  unfold Valid
  decide +kernel

/-- A single exact congruence certifies the splitting of every prime divisor. -/
theorem split_support {t S : ℤ} (hc : (t^2+t+1)%S=0) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hd : (p:ℤ) ∣ S) : p%3=1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd' : (p:ℤ) ∣ t^2+t+1 := dvd_trans hd (Int.dvd_of_emod_eq_zero hc)
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd'
  push_cast at ht
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have k : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<3) k
    omega
  have ht3 : (t:ZMod p)^3=1 := by linear_combination ((t:ZMod p)-1)*ht
  have ht1 : (t:ZMod p)≠1 := by
    intro h
    rw [h] at ht
    apply h3
    linear_combination ht
  have ht0 : (t:ZMod p)≠0 := by intro h; simp [h] at ht3
  have h := ZMod.orderOf_dvd_card_sub_one ht0
  rw [orderOf_eq_prime ht3 ht1] at h
  omega

/-- The two finite branches of the published dyadic formula. -/
def dyadic (v u : ℕ) : ℤ :=
  if v%6=0 ∨ v%6=2 ∨ u%4=3 then -1 else 1

/-- The two signs at three agree in each pair for all twists by n squared. -/
theorem triadic_data :
    rowA.v3=rowB.v3 ∧ rowA.unit3=rowB.unit3 ∧
    rowC.v3=rowD.v3 ∧ rowC.unit3=rowD.unit3 := by decide

def tame (u : ℤ) : ℤ := if u%4=1 then 1 else -1

theorem opposite_pair (e : Fin 3) :
    (if e=0 then
      dyadic (rowA.v2+2*e.val) rowA.unit2.toNat*tame rowA.splitMod4 =
        -(dyadic (rowB.v2+2*e.val) rowB.unit2.toNat*tame rowB.splitMod4)
    else
      dyadic (rowC.v2+2*e.val) rowC.unit2.toNat*tame rowC.splitMod4 =
        -(dyadic (rowD.v2+2*e.val) rowD.unit2.toNat*tame rowD.splitMod4)) := by
  revert e
  decide +kernel

/-- In the hard residue classes an integral radial slope must have discriminant
coefficient 6 modulo 9. This gives a denominator-three obstruction to a
terminal linear switch even if its other primes are entirely unrestricted. -/
theorem terminal_slope :
    ∀ j x y : ZMod 9,
      x^3+y^3+(j*(x+y))^3=3 ∨ x^3+y^3+(j*(x+y))^3=6 →
        1+4*j^3=6 := by decide +kernel

theorem terminal_pair_sum :
    ∀ x y z : ZMod 9, (x+y)^3=0 →
      x^3+y^3+z^3≠3 ∧ x^3+y^3+z^3≠6 := by decide +kernel

theorem terminal_impossibilities :
    ∀ i : ZMod 9, 4*i^3≠6 ∧ 1+4*i^3≠0 := by decide +kernel

end ThreeCubesResearch.Dec26DescentThreeSwitch

#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.certificates
#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.split_support
#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.triadic_data
#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.opposite_pair
#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.terminal_slope
#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.terminal_pair_sum
#print axioms ThreeCubesResearch.Dec26DescentThreeSwitch.terminal_impossibilities
