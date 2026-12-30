import Dec29ICNPell
import Dec29ICNPellLabels

/-! A direct integer output theorem for a Pell unit in the prescribed class. -/

namespace ThreeCubesResearch.ICN.Pell

def rotA (n c M a : ℤ) := 1+2*c^2*K n c*M*a
def rotB (n c M b : ℤ) := 2*c^2*K n c*M*b
def stepR (n c a b : ℤ) := 6*c^6*a+6*c^3*K n c*b
def stepS (n c a b : ℤ) := 2*c^3*K n c*a+6*c^6*K n c*b

theorem integer_output {n c M a b : ℤ} (hc : c ≠ 0) (hk : K n c ≠ 0)
    (hu : (rotA n c M a)^2-3*K n c*(rotB n c M b)^2=1) :
    let e := stepR n c a b
    let f := stepS n c a b
    let y := 1+M*(2*c^2*e)
    let u := c+M*(f-n*e)
    let v := c+M*(f+n*e)
    let m := n-u^3
    m = n*y^3-v^3 ∧ c^2*(v-u)=n*(y-1) ∧
    M ∣ y-1 ∧ M ∣ u-c ∧ M ∣ v-c ∧ M ∣ m-(n-c^3) ∧
    (n-c^3 ∣ M → n-c^3 ∣ m) ∧
    (n*u^3)*(n*u^3+n*m)=(n*u)^3 ∧
    (n*v^3)*(n*v^3+n*m)=(n*v*y)^3 := by
  let e := stepR n c a b
  let f := stepS n c a b
  let r := M*(2*c^2*e)
  let S := 2*c^3+2*c^2*M*f
  let u := c+M*(f-n*e)
  let v := c+M*(f+n*e)
  have hm := move hu
  dsimp only at hm
  have ht : T n c r = 6*c^6*rotA n c M a+3*K n c*(2*c^3)*rotB n c M b := by
    unfold T r e stepR rotA rotB
    ring
  have hs : S = 2*c^3*rotA n c M a+6*c^6*rotB n c M b := by
    unfold S f stepS rotA rotB
    ring
  rw [← ht,← hs] at hm
  have q := recover hk hm
  have eu : 2*c^2*u=S-n*r := by unfold u S r; ring
  have ev : 2*c^2*v=S+n*r := by unfold v S r; ring
  obtain ⟨pu,pv,es⟩ := marks hc (by norm_num) eu ev q
  have dv : M ∣ (n-u^3)-(n-c^3) := by
    refine ⟨-(f-n*e)*(u^2+u*c+c^2),?_⟩
    unfold u
    ring
  change n-u^3=n*(1+r)^3-v^3 ∧ c^2*(v-u)=n*(1+r-1) ∧
    M ∣ 1+r-1 ∧ M ∣ u-c ∧ M ∣ v-c ∧ M ∣ (n-u^3)-(n-c^3) ∧
    (n-c^3 ∣ M → n-c^3 ∣ n-u^3) ∧
    (n*u^3)*(n*u^3+n*(n-u^3))=(n*u)^3 ∧
    (n*v^3)*(n*v^3+n*(n-u^3))=(n*v*(1+r))^3
  rw [show (1:ℤ)+r-1=r by ring,add_comm 1 r]
  refine ⟨?_,es,⟨2*c^2*e,rfl⟩,⟨f-n*e,?_⟩,⟨f+n*e,?_⟩,dv,?_,?_,?_⟩
  · linear_combination pv
  · unfold u; ring
  · unfold v; ring
  · intro h
    have d := dvd_add (dvd_trans h dv) (dvd_refl (n-c^3))
    rwa [sub_add_cancel] at d
  · simpa using Sextic.integral_point (n:=n) (m:=n-u^3)
      (u:=u) (z:=(1:ℤ)) pu
  · exact Sextic.integral_point pv

#print axioms integer_output
end ThreeCubesResearch.ICN.Pell
