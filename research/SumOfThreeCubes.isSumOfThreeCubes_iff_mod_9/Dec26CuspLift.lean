import Dec26BranchTransfer

/-! Lift A² = B³ to one root modulo a large divisor of A² − B³. -/
namespace ThreeCubesResearch.CuspIndex

private theorem split (x y : ℤ) :
    ∃ m u v : ℤ, x=m*u ∧ y=m*v ∧ IsCoprime u v := by
  by_cases h : x.gcd y=0
  · have a := Int.gcd_dvd_left x y
    have b := Int.gcd_dvd_right x y
    rw [h,Nat.cast_zero,zero_dvd_iff] at a b
    exact ⟨0,1,0,by rw [a,zero_mul],by rw [b,zero_mul],⟨1,0,by norm_num⟩⟩
  obtain ⟨u,v,co,hu,hv⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero h)
  exact ⟨_,u,v,hu.trans (mul_comm _ _),hv.trans (mul_comm _ _),
    Int.isCoprime_iff_gcd_eq_one.mpr co⟩

private theorem recover {m x y n : ℤ} (co : IsCoprime x y)
    (h : n ∣ m*x) (k : n ∣ m*y) : n ∣ m := by
  obtain ⟨a,b,e⟩ := co
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨a*u+b*v,?_⟩
  linear_combination a*hu+b*hv-m*e

variable {a b J L j t d u v : ℤ}

theorem local_root (co : IsCoprime a b) (e : L=a^2-J*b^3) :
    ∃ c : ℤ, L ∣ c^2-J*b ∧ L ∣ c^3-J*a := by
  have hc : IsCoprime L b := by
    rw [e,show a^2-J*b^3=a^2+(-J*b^2)*b by ring]
    exact (co.pow_left (m:=2)).add_mul_right_left _
  obtain ⟨m,n,hm⟩ := hc
  let c := n*a
  have h : c*b-a=L*(-m*a) := by
    unfold c
    linear_combination a*hm
  have hs : L ∣ c^2-J*b := by
    apply (show IsCoprime L (b^2) from
      IsCoprime.pow_right (show IsCoprime L b from ⟨m,n,hm⟩)).dvd_of_dvd_mul_left
    refine ⟨1-m*a*(c*b+a),?_⟩
    linear_combination (c*b+a)*h-e
  obtain ⟨k,hk⟩ := hs
  exact ⟨c,⟨k,hk⟩,c*k-J*m*a,by linear_combination c*hk+J*h⟩

theorem glue {c : ℤ} (hs : L ∣ c^2-J*b) (hc : L ∣ c^3-J*a)
    (ej : J=d*j) (et : L=d*t) (hu : u*j+v*t=1) :
    J*t ∣ (u*j*c)^2-J*b ∧ J*t ∣ (u*j*c)^3-J*a := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨l,hl⟩ := hc
  rw [ej,et] at hk hl
  rw [ej]
  constructor
  · refine ⟨u^2*j*k-v*(u*j+1)*b,?_⟩
    linear_combination (u*j)^2*hk+d*j*b*(u*j+1)*hu
  · refine ⟨u^3*j^2*l-v*((u*j)^2+u*j+1)*a,?_⟩
    linear_combination (u*j)^3*hl+d*j*a*((u*j)^2+u*j+1)*hu

theorem lift (A B : ℤ) :
    ∃ c f g : ℤ, f*g=A^2-B^3 ∧ f ∣ c^2-B ∧ f ∣ c^3-A ∧
      g ∣ f^2 ∧ g ∣ c^4 ∧ g ∣ B^2 ∧
      (∀ n : ℤ, n ∣ A → n ∣ B → n ∣ f) ∧
      (∀ n : ℤ, n ∣ A → n ∣ B → n^2 ∣ A → n^2 ∣ g) := by
  obtain ⟨J,a,b,rfl,rfl,co⟩ := split A B
  let L := a^2-J*b^3
  obtain ⟨c,hs,hc⟩ := local_root co (J:=J) (L:=L) rfl
  obtain ⟨d,j,t,ej,et,hjt⟩ := split J L
  obtain ⟨u,v,hu⟩ := hjt
  obtain ⟨hs',hc'⟩ := glue hs hc ej et hu
  have hsq : J*d ∣ J^2 := ⟨j,by rw [ej]; ring⟩
  have hij : J ∣ (u*j*c)^2 := by
    have h := dvd_add ((dvd_mul_right J t).trans hs') (dvd_mul_right J b)
    rwa [sub_add_cancel] at h
  refine ⟨u*j*c,J*t,J*d,?_,hs',hc',?_,?_,?_,?_,?_⟩
  · change a^2-J*b^3=d*t at et
    linear_combination -J^2*et
  · exact hsq.trans (pow_dvd_pow_of_dvd (dvd_mul_right J t) _)
  · rw [show 4=2*2 by rfl,pow_mul]
    exact hsq.trans (pow_dvd_pow_of_dvd hij _)
  · exact hsq.trans (pow_dvd_pow_of_dvd (dvd_mul_right J b) _)
  · exact fun _ h k => (recover co h k).trans (dvd_mul_right J t)
  · intro n ha hb hn
    have hnn := pow_dvd_pow_of_dvd (recover co ha hb) 2
    have hl : n^2 ∣ J*L := by
      rw [show J*L=J*a*a-J^2*b^3 by unfold L; ring]
      exact dvd_sub (hn.mul_right _) (hnn.mul_right _)
    apply recover (show IsCoprime j t from ⟨u,v,hu⟩)
    · rwa [mul_assoc,←ej,←sq]
    · rwa [mul_assoc,←et]

#print axioms local_root
#print axioms glue
#print axioms lift

end ThreeCubesResearch.CuspIndex
