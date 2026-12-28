import Dec27GEShiftLift

/-! At two and three, scaling the moving coordinate by the characteristic
makes the lifted polynomial linear modulo that prime. -/
namespace ThreeCubesResearch.GURec.State.Shift

variable {n u p Z : ℤ}

theorem two (level : n=u^3+2*p^3-3*u*p*Z) (cp : IsCoprime u p)
    (pa : u ≡ n [ZMOD 2]) : Near 2 n u := by
  by_cases even : 2∣u
  · have hp : 2∣p-1 := by
      by_contra h
      have h2 : 2∣p := by omega
      have e := cp.isUnit_of_dvd' even h2
      norm_num [Int.isUnit_iff] at e
    obtain ⟨a,ha⟩ := even
    obtain ⟨b,hb⟩ := hp
    have pb : p=2*b+1 := by omega
    let d := Z-1
    let t := a*Z
    have x : u+1+d*u=2*t+1 := by dsimp [t,d];rw [ha];ring
    apply wild d 1 (3*(1+2*(t^2+t)))
    · have h : ∀ i j z : ZMod 4,
          (2*i+1+(z-1)*(2*i))^3+1^3+((z-1)*(2*i))^3-
          ((2*i)^3+2*(2*j+1)^3-3*(2*i)*(2*j+1)*z)=0 := by decide
      rw [level,ha,pb]
      change (4:ℤ) ∣ _
      rw [←(show ((4:ℕ):ℤ)=(4:ℤ) by decide),←ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold d
      push_cast
      exact h _ _ _
    · rw [x];norm_num;ring
    · push_cast
      rw [show (2:ZMod 2)=0 by decide]
      simp
      decide
    · rw [x]
      push_cast
      rw [show (2:ZMod 2)=0 by decide]
      ring_nf
      decide
  · have hu : (u:ZMod 2)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff u 1 2).mpr
        (show u ≡ 1 [ZMOD 2] by unfold Int.ModEq;omega)
    have hn : (n:ZMod 2)=1 := ((ZMod.intCast_eq_intCast_iff n u 2).mpr pa.symm).trans hu
    apply simple 0 (0:ZMod 2)
    · simp [hu,hn]
    · simp [hu]
      decide

private theorem tab : ∀ a b : Fin 9, Mark a.val b.val →
    ∃ y d : Fin 3,
      (((b.val:ℤ)+y.val+d.val*(b.val:ℤ))^3+(y.val:ℤ)^3+(d.val*(b.val:ℤ))^3
        -(a.val:ℤ))%9=0 ∧
      (((b.val:ℤ)+y.val+d.val*(b.val:ℤ))^2+(y.val:ℤ)^2)%3≠0 := by
  unfold Mark
  decide

theorem three (m : Mark n u) : Near 3 n u := by
  let a : Fin 9 := ⟨(n%9).toNat,by omega⟩
  let b : Fin 9 := ⟨(u%9).toNat,by omega⟩
  have ha : (a.val:ℤ)=n%9 := by dsimp [a];omega
  have hb : (b.val:ℤ)=u%9 := by dsimp [b];omega
  have mm : Mark a.val b.val := by unfold Mark at *;omega
  obtain ⟨y,d,e,f⟩ := tab a b mm
  have bu : (u:ZMod 9)=b.val := by
    simpa using (ZMod.intCast_eq_intCast_iff u b.val 9).mpr
      (by unfold Int.ModEq; omega)
  have au : (n:ZMod 9)=a.val := by
    simpa using (ZMod.intCast_eq_intCast_iff n a.val 9).mpr
      (by unfold Int.ModEq; omega)
  have bu' : (u:ZMod 3)=b.val := by
    simpa using (ZMod.intCast_eq_intCast_iff u b.val 3).mpr
      (by unfold Int.ModEq; omega)
  apply wild d.val y.val ((u+y.val+d.val*u)^2+(y.val:ℤ)^2)
  · change (9:ℤ) ∣ _
    have k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (Int.dvd_of_emod_eq_zero e)
    rw [←(show ((9:ℕ):ℤ)=(9:ℤ) by decide),←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at k ⊢
    rw [bu,au]
    exact k
  · norm_num
  · intro h
    push_cast at h
    rw [bu'] at h
    apply f
    apply Int.emod_eq_zero_of_dvd
    rw [←(show ((3:ℕ):ℤ)=(3:ℤ) by decide),←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  · push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul]

#print axioms two
#print axioms three
end ThreeCubesResearch.GURec.State.Shift
