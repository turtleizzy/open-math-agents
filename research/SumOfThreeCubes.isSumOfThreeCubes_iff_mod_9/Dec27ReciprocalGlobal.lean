import Dec27CubicPell

/-! Primitive global solutions to the diagonal equation with prescribed divisors of the slope. -/
namespace ThreeCubesResearch.ReciprocalPlane

variable {d z m n a b c : ℤ}

private theorem UnitMod.sq (hu : UnitMod d m a b c) :
    UnitMod d m (p₀ d a b c a b c) (p₁ d a b c a b c) (p₂ a b c a b c) := by
  obtain ⟨hn,⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := hu
  refine ⟨by rw [norm_mul,hn,mul_one],⟨(a+1)*i+d*j*c+d*l*b,?_⟩,
    ⟨2*a*j+d*c*l,?_⟩,⟨2*a*l+b*j,?_⟩⟩
  · unfold p₀
    linear_combination (a+1)*hi+d*c*hj+d*b*hl
  · unfold p₁
    linear_combination 2*a*hj+d*c*hl
  · unfold p₂
    linear_combination 2*a*hl+b*hj

private theorem turn (hd : Noncube d) (hm : m≠0) (hn : z^3+d≠0) :
    ∃ a b c : ℤ, UnitMod d m a b c ∧ b+z*c≠0 := by
  obtain ⟨a,b,c,hu,hne⟩ := cubic_pell hd hm
  by_cases h : b+z*c=0
  · refine ⟨_,_,_,hu.sq,?_⟩
    have hc : c≠0 := by
      intro e
      rw [e,mul_zero,add_zero] at h
      exact hne.elim (fun f => f h) (fun f => f e)
    unfold p₁ p₂
    intro e
    apply mul_ne_zero hn (pow_ne_zero 2 hc)
    linear_combination e - (2*a+z*b-z^2*c)*h
  · exact ⟨a,b,c,hu,h⟩

theorem turned_norm (hd : Noncube d) (hm : m≠0) (hn : n=z^3+d) (h0 : n≠0) :
    ∃ r s t : ℤ, norm d r s t=n ∧ t≠0 ∧ m∣r-z ∧ m∣s-1 ∧ m∣t := by
  obtain ⟨a,b,c,⟨hu,⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩,hne⟩ :=
    turn hd hm (hn ▸ h0 : z^3+d≠0)
  refine ⟨z*a+d*c,a+z*b,b+z*c,?_,hne,⟨z*i+d*l,?_⟩,⟨i+z*j,?_⟩,⟨j+z*l,?_⟩⟩
  · have h := norm_mul d z 1 0 a b c
    rw [hu,mul_one] at h
    simp only [p₀,p₁,p₂,norm] at h
    unfold norm
    linear_combination h-hn
  · linear_combination z*hi+d*hl
  · linear_combination hi+z*hj
  · linear_combination hj+z*hl

theorem nondegenerate_binary (hd : Noncube d) (hm : m≠0) (hn : n=z^3+d) :
    ∃ a c u v : ℤ, IsCoprime a c ∧ a≠0 ∧ c≠0 ∧ n*m∣a ∧ H a c d≠0 ∧
      IsCoprime u v ∧ IsCoprime v (n*m) ∧ u^3+d*v^3=n*H a c d ∧ H a c d ∣ a*u+c*v := by
  have h0 : n≠0 := by
    intro h
    apply hd (-z)
    linear_combination h-hn
  obtain ⟨r,s,t,hN,ht,_,hs,hdiv⟩ :=
    turned_norm hd (mul_ne_zero h0 (mul_ne_zero hm (by decide : (2:ℤ)≠0))) hn h0
  obtain ⟨a,c,g,u,v,hac,hc,ha,hdv,huv,hv,he,hg⟩ :=
    global_binary hN (.inr ht) hs hdiv
  have hna : a≠0 := by intro e;rw [e,mul_zero] at ha;exact ht ha
  have hnc : c≠0 := by
    intro e
    rw [e,mul_zero] at hc
    obtain ⟨k,hk⟩ := hs
    rw [hc] at hk
    exact (by decide : ¬(2:ℤ)∣0-1) ⟨n*m*k,by linear_combination hk⟩
  have hH : H a c d≠0 := fun h => hna (hd.homogeneous (sub_eq_zero.mp h))
  rw [←mul_assoc] at hdv hv
  exact ⟨a,c,u,v,hac,hna,hnc,dvd_trans (dvd_mul_right _ _) hdv,
    hH,huv,hv.of_mul_right_left,he,g,hg.trans (mul_comm _ _)⟩

#print axioms nondegenerate_binary
#print axioms turned_norm
end ThreeCubesResearch.ReciprocalPlane
