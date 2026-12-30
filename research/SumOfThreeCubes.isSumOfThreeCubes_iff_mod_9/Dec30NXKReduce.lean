import Dec30NXKSplit

/-! A common factor after reduction must divide the cube of the parameter. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

noncomputable def red : ℤ[X] →+* F[X] := mapRingHom (Int.castRingHom F)

theorem red_X : red X=X := Polynomial.map_X _

theorem onto : Function.Surjective red :=
  Polynomial.map_surjective _ (ZMod.ringHom_surjective _)

theorem eval_red (p : ℤ[X]) (w : ℤ) : (red p).eval (w:F)=((p.eval w:ℤ):F) := by
  change (p.map (Int.castRingHom F)).eval (Int.castRingHom F w)=Int.castRingHom F _
  rw [eval_map_apply]

theorem kernel {p : ℤ[X]} (h : red p=0) : (3:ℤ[X]) ∣ p := by
  rw [show (3:ℤ[X])=C (3:ℤ) by simp,Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have q := congrArg (fun f : F[X] => f.coeff i) h
  change (p.map (Int.castRingHom F)).coeff i=(0:F[X]).coeff i at q
  rw [coeff_map,coeff_zero] at q
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff i) 3).mp q

theorem lift_factor {p : ℤ[X]} {h : F[X]} {H : ℤ[X]} (r : red H=h) (e : h ∣ red p) :
    ∃ u v : ℤ[X], p=H*u+3*v := by
  obtain ⟨g,hg⟩ := e
  obtain ⟨u,rfl⟩ := onto g
  obtain ⟨v,hv⟩ := kernel (p:=p-H*u) (by rw [map_sub,map_mul,r,hg,sub_self])
  exact ⟨u,v,by linear_combination hv⟩

theorem divide_factor {x y z H : ℤ[X]} (h : red H≠0)
    (p : phi x y z=3*X^3) (u : red H ∣ red x)
    (v : red H ∣ red y) (w : red H ∣ red z) :
    red H ∣ X^3 := by
  obtain ⟨a,b,rfl⟩ := lift_factor (H:=H) rfl u
  obtain ⟨c,d,rfl⟩ := lift_factor (H:=H) rfl v
  obtain ⟨e,f,rfl⟩ := lift_factor (H:=H) rfl w
  let R := H^2*phi a c e + 3*H*polar a c e b d f + 9*polar b d f a c e
  have i : 3*X^3=H*R+27*phi b d f := by
    rw [←p]
    unfold R polar phi
    ring
  have j : red R=0 := by
    have q := congrArg red i
    simp only [map_mul,map_pow,map_ofNat,zeroF,zero_mul,
      show (27:F[X])=0 by linear_combination 9*zeroF,add_zero,map_add] at q
    exact (mul_eq_zero.mp q.symm).resolve_left h
  obtain ⟨g,hg⟩ := kernel j
  have l : X^3=H*g+9*phi b d f := by
    apply mul_left_cancel₀ (show (3:ℤ[X])≠0 by norm_num)
    linear_combination i+H*hg
  have s := congrArg red l
  simp only [map_mul,map_pow,map_add,red_X,map_ofNat,
    show (9:F[X])=0 by linear_combination 3*zeroF,zero_mul,add_zero] at s
  exact ⟨_,s⟩


theorem at_zero {z : F[X]} (nz : z.eval 0≠0) : IsCoprime X z := by
  obtain ⟨q,hq⟩ : X ∣ z-C (z.eval 0) := by
    have e : X-C (0:F) ∣ z-C (z.eval 0) := by
      rw [Polynomial.dvd_iff_isRoot,IsRoot]
      simp
    simpa using e
  have v : C ((z.eval 0)⁻¹)*C (z.eval 0)=1 := by
    rw [←map_mul,inv_mul_cancel₀ nz,map_one]
  refine ⟨-q*C ((z.eval 0)⁻¹),C ((z.eval 0)⁻¹),?_⟩
  linear_combination v+C ((z.eval 0)⁻¹)*hq

theorem primitive {x y z : ℤ[X]} (p : phi x y z=3*X^3)
    (h : (red z).eval 0≠0) : PrimeToAll (red x) (red y) (red z) := by
  have cp := at_zero h
  intro g i j k
  obtain ⟨H,rfl⟩ := onto g
  have hn : red H≠0 := by intro e;rw [e,zero_dvd_iff] at k;rw [k] at h;simp at h
  have e := divide_factor hn p i j k
  obtain ⟨u,v,hu⟩ := cp.pow_left (m:=3)
  apply isUnit_of_dvd_one
  rw [←hu]
  exact dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right k _)

#print axioms primitive

#print axioms kernel
#print axioms divide_factor
end Klein

end ThreeCubesResearch.NX
