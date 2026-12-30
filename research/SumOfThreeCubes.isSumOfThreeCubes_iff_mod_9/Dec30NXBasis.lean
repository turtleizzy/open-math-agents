import Dec30NXCompress

/-! Elementary integral bases for the plane of a flag. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual

set_option maxHeartbeats 2000000

def content (v : Vec ℤ) : ℤ := (Int.gcd v.r (Int.gcd v.s v.t : ℤ) : ℤ)
def zeroV : Vec ℤ := ⟨0,0,0⟩

theorem content_data {n : Vec ℤ} (h : n ≠ zeroV) :
    content n ≠ 0 ∧ ∃ (m z : Vec ℤ), n=sc (content n) m ∧ dot z m=1 := by
  let d : ℤ := Int.gcd n.s n.t
  let u := Int.gcdA n.s n.t
  let v := Int.gcdB n.s n.t
  let a := Int.gcdA n.r d
  let b := Int.gcdB n.r d
  have f : d=n.s*u+n.t*v := Int.gcd_eq_gcd_ab _ _
  have g : content n=n.r*a+d*b := Int.gcd_eq_gcd_ab _ _
  have h₁ : content n ∣ n.r := Int.gcd_dvd_left _ _
  have h₂ : content n ∣ d := Int.gcd_dvd_right _ _
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨B,hB⟩ := h₂.trans (Int.gcd_dvd_left n.s n.t)
  obtain ⟨C,hC⟩ := h₂.trans (Int.gcd_dvd_right n.s n.t)
  have t : n=sc (content n) ⟨A,B,C⟩ := Vec.ext hA hB hC
  have hn : content n ≠ 0 := by
    intro e
    rw [e] at t
    apply h
    simpa [sc,zeroV] using t
  refine ⟨hn,⟨A,B,C⟩,⟨a,b*u,b*v⟩,t,?_⟩
  apply mul_left_cancel₀ hn
  simp only [dot]
  linear_combination -g-b*f-a*hA-b*u*hB-b*v*hC

theorem as_cross (m : Vec ℤ) : ∃ u w : Vec ℤ, cross u w=m := by
  let d : ℤ := Int.gcd m.r m.s
  let r := Int.gcdA m.r m.s
  let s := Int.gcdB m.r m.s
  have h : d=m.r*r+m.s*s := Int.gcd_eq_gcd_ab _ _
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left m.r m.s
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right m.r m.s
  change m.r=d*a at ha
  change m.s=d*b at hb
  by_cases e : d=0
  · refine ⟨⟨1,0,0⟩,⟨0,m.t,0⟩,?_⟩
    apply Vec.ext <;> simp [cross,ha,hb,e]
  have k : a*r+b*s=1 := by
    apply mul_left_cancel₀ e
    linear_combination -h-r*ha-s*hb
  refine ⟨⟨b,-a,0⟩,⟨m.t*r,m.t*s,-d⟩,?_⟩
  apply Vec.ext <;> simp only [cross]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination m.t*k

structure Adapted (n : Vec ℤ) (u w z : Vec ℤ) : Prop where
  data : n=sc (content n) (cross u w)
  orientation : dot z (cross u w)=1
  nonzero : content n ≠ 0

theorem adapted_basis {n : Vec ℤ} (h : n ≠ zeroV) :
    ∃ u w z : Vec ℤ, Adapted n u w z := by
  obtain ⟨hc,m,z,e,f⟩ := content_data h
  obtain ⟨u,w,rfl⟩ := as_cross m
  exact ⟨u,w,z,e,f,hc⟩

theorem normal_ne {v : Vec Eis} (u : zeroLine v) (hp : Primitive v)
    (hd : denominator v≠0) : normal v ≠ zeroV := by
  obtain ⟨l,hl⟩ := hp
  have h := determinant u hl hd
  intro e
  simp [e,zeroV,dot] at h
  exact hd h

#print axioms content_data
#print axioms adapted_basis
#print axioms normal_ne

end ThreeCubesResearch.NX
