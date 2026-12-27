import Dec27TurnReal

/-! Full local matching for a fixed noncube shift, with the same divisor at every place. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn

variable {d n z m r s t p : ℤ}

def Everywhere (d r s t p : ℤ) := p∣d ∧ Soluble ℝ d r s t p ∧
  ∀ l : ℕ, ∀ [Fact l.Prime], Soluble ℤ_[l] d r s t p

def Primitive (n d m s t : ℤ) : Prop :=
  ∃ a c g u v : ℤ, IsCoprime a c ∧ a≠0 ∧ c≠0 ∧ s=g*c ∧ t=g*a ∧ n*m∣a ∧
    IsCoprime u v ∧ IsCoprime v (n*m) ∧ H a c d≠0 ∧
    u^3+d*v^3=n*H a c d ∧ a*u+c*v=g*H a c d

def Concentrated (s t : ℤ) := ∀ l : ℕ, 0<l → l≤3000012 →
  (s:ZMod l)=1 ∧ (t:ZMod l)=0

theorem concentrated_points (hd : Noncube d) (ht : t≠0)
    (hs : Concentrated s t) (h9 : Allow9 d) (h7 : AwaySeven d) (r : ℤ) :
    Everywhere d r s t d := by
  have h0 : d≠0 := fun he => hd 0 (by rw [he];ring)
  have hh : H t s d≠0 := fun e => ht (hd.homogeneous (sub_eq_zero.mp e))
  refine ⟨dvd_refl _,real_point (mul_one d).symm one_ne_zero h0 hh _,?_⟩
  obtain ⟨s9,t9⟩ := hs 9 (by decide) (by decide)
  obtain ⟨s7,_⟩ := hs 7 (by decide) (by decide)
  apply everywhere_padic r (mul_one d).symm
  · exact Or.inr ⟨rfl,by simpa [s9] using h9⟩
  · simp [t9]
  · unfold AwaySeven at *
    simpa [s7] using h7
  · intro l hl he _
    simp [(hs l hl.pos he).2]

private theorem modulus (B : ℕ) : ∃ L : ℤ, L≠0 ∧ ∀ l : ℕ, 0<l → l≤B → (l:ℤ)∣L := by
  exact ⟨B.factorial,by exact_mod_cast Nat.factorial_ne_zero B,fun l hl he =>
    by exact_mod_cast Nat.dvd_factorial hl he⟩

theorem fixed_shift_concentrated (hd : Noncube d) (hn : n=z^3+d) (hm : m≠0)
    (h9 : Allow9 d) (h7 : AwaySeven d) :
    ∃ r s t : ℤ, norm d r s t=n ∧ t≠0 ∧ s≠0 ∧ H t s d≠0 ∧
      n*m∣r-z ∧ n*m∣s-1 ∧ n*m∣t ∧ Concentrated s t ∧ Primitive n d m s t ∧ Everywhere d r s t d := by
  have h0 : n≠0 := by
    intro h
    apply hd (-z)
    linear_combination h-hn
  obtain ⟨L,hL,hdiv⟩ := modulus 3000012
  obtain ⟨r,s,t,hr,ht,hr',hs,ht'⟩ :=
    turned_norm hd (mul_ne_zero (mul_ne_zero h0 hm) hL) hn h0
  have hall : Concentrated s t := by
    intro l hl h
    have hdl := dvd_mul_of_dvd_right (hdiv l hl h) (n*m)
    have ds := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (hdl.trans hs)
    rw [Int.cast_sub,Int.cast_one,sub_eq_zero] at ds
    exact ⟨ds,(ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (hdl.trans ht')⟩
  have ns : s≠0 := by
    intro he
    have h := (hall 3 (by decide) (by decide)).1
    rw [he,Int.cast_zero] at h
    exact zero_ne_one h
  have dm : n*m ∣ n*m*L := dvd_mul_right _ _
  obtain ⟨a,c,g,u,v,hac,hc,ha,hdv,huv,hv,he,hg⟩ :=
    global_binary hr (.inr ht) (dm.trans hs) (dm.trans ht')
  have na : a≠0 := by intro e;rw [e,mul_zero] at ha;exact ht ha
  have nc : c≠0 := by intro e;rw [e,mul_zero] at hc;exact ns hc
  exact ⟨r,s,t,hr,ht,ns,fun h => ht (hd.homogeneous (sub_eq_zero.mp h)),dm.trans hr',
    dm.trans hs,dm.trans ht',hall,⟨a,c,g,u,v,hac,na,nc,hc,ha,hdv,huv,hv,
      fun h => na (hd.homogeneous (sub_eq_zero.mp h)),he,hg⟩,
    concentrated_points hd ht hall h9 h7 r⟩

theorem fixed_shift (hd : Noncube d) (hn : n=z^3+d) (hm : m≠0)
    (h9 : Allow9 d) (h7 : AwaySeven d) :
    ∃ r s t : ℤ, norm d r s t=n ∧ t≠0 ∧ s≠0 ∧ H t s d≠0 ∧
      n*m∣r-z ∧ Primitive n d m s t ∧ Everywhere d r s t d := by
  obtain ⟨r,s,t,e,nt,ns,hh,hr,_,_,_,hp,hw⟩ := fixed_shift_concentrated hd hn hm h9 h7
  exact ⟨r,s,t,e,nt,ns,hh,hr,hp,hw⟩

#print axioms fixed_shift_concentrated
#print axioms fixed_shift
end ThreeCubesResearch.ReciprocalPlane.Turn
