import Dec27FourLift

/-! An exact limitation of the integral plane lattice at 3. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine

private theorem small : ∀ u v k : ZMod 3,
    (u*v*k)^2*((u^2+v^2)*k)=0 → u*v*k=0 := by decide

theorem nine {u v k l : ℤ} (h : 9 ∣ F u v k l) : 27 ∣ F u v k l := by
  let t := u*v*k
  let c := (u^2+v^2)*k
  have he : F u v k l=(l+t)^3+3*(t^2*(l+t)-4*t^2*c-6*t^2*l+3*t*(c+l)^2) := by
    unfold F A m t c
    ring
  obtain ⟨j,hj⟩ := h
  rw [he] at hj
  have hd : (3:ℤ) ∣ (l+t)^3 := by omega
  have hd1 : (3:ℤ) ∣ l+t := (Int.prime_three.dvd_of_dvd_pow hd)
  obtain ⟨w,hw⟩ := hd1
  have htc : (3:ℤ) ∣ t^2*c := by
    rw [hw] at hj
    ring_nf at hj
    omega
  have ht : (3:ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).mp (by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr htc
    unfold t c at hz
    push_cast at hz
    unfold t
    push_cast
    exact small _ _ _ hz)
  obtain ⟨a,ha⟩ := ht
  rw [he,hw,ha]
  refine ⟨w^3+3*a^2*w-4*a^2*c-6*a^2*l+a*(c+l)^2,?_⟩
  ring

theorem nine_adic {n u v : ℤ} (h : Has ℤ_[3] n u v)
    (h9 : 9 ∣ n) : 27 ∣ n := by
  let f : ℤ_[3] →+* ZMod 27 := PadicInt.toZModPow 3
  obtain ⟨k,l,hk⟩ := h
  have hr := congrArg f hk
  let K : ℤ := (f k).val
  let L : ℤ := (f l).val
  have he : (27:ℤ) ∣ F u v K L-n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
    unfold F A m at hr ⊢
    simp only [map_add,map_mul,map_sub,map_intCast,map_ofNat,map_pow] at hr
    push_cast
    rw [show (K:ZMod 27)=f k by simp [K],show (L:ZMod 27)=f l by simp [L],hr,sub_self]
  have hd : 9 ∣ F u v K L := by omega
  have := nine hd
  omega

#print axioms nine_adic
end ThreeCubesResearch.RaySufficiency.HesseLine
