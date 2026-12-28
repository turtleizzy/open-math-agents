import Dec26MAHallSum

/-! An elementary argument for nonsingular diagonal binary cubics over prime fields.
The induction uses the first positive integer r that is a cubic nonresidue.
If x³ + r y³ = r² were insoluble, every k < p prime to r would be a cube. -/

namespace ThreeCubesResearch.Dec27GE.Diagonal

variable {p m : ℕ} [Fact p.Prime]

theorem classes (hp : p-1=3*m) (hm : 0<m)
    {r : ZMod p} (hr : r≠0) (non : ¬ ∃ a : ZMod p, a^3=r) (x : ZMod p) :
    ∃ a : ZMod p, a^3=x ∨ r*a^3=x ∨ r^2*a^3=x := by
  by_cases hz : x=0
  · exact ⟨0,Or.inl (by simp [hz])⟩
  have hp3 (u : ZMod p) (hu : u≠0) : (u^m)^3=1 := by
    rw [←pow_mul,mul_comm,←hp,ZMod.pow_card_sub_one_eq_one hu]
  have h : (r^m)^2+r^m+1=0 := by
    have ht : r^m≠1 := fun hh => non (MAHall.cube_of_pow hp hm hh)
    apply (mul_eq_zero.mp (show (r^m-1)*((r^m)^2+r^m+1)=0 by
      linear_combination hp3 r hr)).resolve_left (sub_ne_zero.mpr ht)
  have f : (x^m-1)*(x^m-r^m)*(x^m-(r^m)^2)=0 := by
    linear_combination hp3 x hz + (x^m-1)*hp3 r hr - (x^m-1)*x^m*h
  have cast {b : ZMod p} (hb : b≠0) (e : x^m=b^m) : ∃ a, b*a^3=x := by
    obtain ⟨a,ha⟩ := MAHall.cube_of_pow hp hm (x:=x/b)
      (by rw [div_pow,e,div_self (pow_ne_zero _ hb)])
    exact ⟨a,by rw [ha];field_simp⟩
  rcases mul_eq_zero.mp f with h' | h'
  · rcases mul_eq_zero.mp h' with ha | ha
    · obtain ⟨a,ha'⟩ := MAHall.cube_of_pow hp hm (sub_eq_zero.mp ha)
      exact ⟨a,Or.inl ha'⟩
    · obtain ⟨a,ha'⟩ := cast hr (sub_eq_zero.mp ha)
      exact ⟨a,Or.inr (Or.inl ha')⟩
  · have eq : x^m=(r^2)^m := by
      rw [←pow_mul,mul_comm 2 m,pow_mul]
      exact sub_eq_zero.mp h'
    obtain ⟨a,ha⟩ := cast (pow_ne_zero _ hr) eq
    exact ⟨a,Or.inr (Or.inr ha)⟩

private theorem first {c : ZMod p} (non : ¬ ∃ a : ZMod p, a^3=c) :
    ∃ r : ℕ, r.Prime ∧ r<p ∧ (¬ ∃ a : ZMod p, a^3=r) ∧
      ∀ k : ℕ, k<r → ∃ a : ZMod p, a^3=k := by
  classical
  have ex : ∃ i : ℕ, ¬ ∃ a : ZMod p, a^3=i :=
    ⟨c.val,by rw [ZMod.natCast_zmod_val]; exact non⟩
  let r := Nat.find ex
  have hnon : ¬ ∃ a : ZMod p, a^3=r := Nat.find_spec ex
  have below (k : ℕ) (hk : k<r) : ∃ a : ZMod p, a^3=k :=
    not_not.mp (Nat.find_min ex hk)
  have hrp : r<p := lt_of_le_of_lt (Nat.find_min' ex (m:=c.val)
    (by rw [ZMod.natCast_zmod_val];exact non)) c.val_lt
  have hr : 2≤r := by
    by_contra! hr
    interval_cases r
    · exact hnon ⟨0,by simp⟩
    · exact hnon ⟨1,by simp⟩
  refine ⟨r,?_,hrp,hnon,below⟩
  by_contra h
  obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq hr).mp h
  obtain ⟨x,hx⟩ := below a ha
  obtain ⟨y,hy⟩ := below b hb
  exact hnon ⟨x*y,by rw [mul_pow,hx,hy,←Nat.cast_mul,e]⟩

private theorem steps {r : ℕ} (pr : r.Prime)
    (small : ∀ k : ℕ, k<r → ∃ a : ZMod p, a^3=k)
    (k : ℕ) (hk : r<k) (hd : ¬ r ∣ k)
    (ih : ∀ i : ℕ, i<k → ¬ r ∣ i → ∃ a : ZMod p, a^3=i) :
    (∃ x y : ZMod p, x^3+r*y^3=k) ∧ (∃ x y : ZMod p, x^3+k*y^3=(r:ZMod p)^2) := by
  have h0 := pr.pos
  have hk0 : 0<k := h0.trans hk
  by_cases e : k<r^2
  · have eq : k/r<r := (Nat.div_lt_iff_lt_mul h0).mpr (by simpa [sq] using e)
    have ef : r^2/k<r := (Nat.div_lt_iff_lt_mul hk0).mpr (by
      rw [sq];exact Nat.mul_lt_mul_of_pos_left hk h0)
    have hn : ¬ r ∣ r^2/k := fun h =>
      (Nat.not_le.mpr ef) (Nat.le_of_dvd (Nat.div_pos e.le hk0) h)
    have ht : ¬ r ∣ r^2%k := by
      intro h
      have hsum : r ∣ r^2%k + k*(r^2/k) := by
        rw [Nat.mod_add_div,sq];exact dvd_mul_right _ _
      exact (pr.dvd_mul.mp ((Nat.dvd_add_right h).mp hsum)).elim hd hn
    obtain ⟨x,hx⟩ := small (k%r) (Nat.mod_lt k h0)
    obtain ⟨y,hy⟩ := small (k/r) eq
    obtain ⟨z,hz⟩ := ih _ (Nat.mod_lt (r^2) hk0) ht
    obtain ⟨w,hw⟩ := small (r^2/k) ef
    refine ⟨⟨x,y,?_⟩,⟨z,w,?_⟩⟩
    · rw [hx,hy,←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div]
    · rw [hz,hw,←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div,Nat.cast_pow]
  · have hsq : r ∣ r^2 := by rw [sq];exact dvd_mul_right _ _
    have hle := le_of_not_gt e
    have hsub : k-r^2<k := Nat.sub_lt hk0 (pow_pos h0 2)
    obtain ⟨x,hx⟩ := ih _ (Nat.sub_lt hk0 h0)
      (fun h => hd ((Nat.dvd_sub_iff_left hk.le (dvd_refl r)).mp h))
    obtain ⟨z,hz⟩ := ih _ hsub
      (fun h => hd ((Nat.dvd_sub_iff_left hle hsq).mp h))
    rw [Nat.cast_sub hk.le] at hx
    rw [Nat.cast_sub hle,Nat.cast_pow] at hz
    refine ⟨⟨x,1,?_⟩,⟨-z,1,?_⟩⟩
    · linear_combination hx
    · linear_combination -hz

private theorem at_square (hp : p-1=3*m) (hm : 0<m)
    {r : ℕ} (pr : r.Prime) (hrp : r<p) (non : ¬ ∃ a : ZMod p, a^3=r)
    (small : ∀ k : ℕ, k<r → ∃ a : ZMod p, a^3=k) :
    ∃ x y : ZMod p, x^3+r*y^3=(r:ZMod p)^2 := by
  by_contra bad
  have h0 := pr.pos
  have hr : (r:ZMod p)≠0 := fun h => non ⟨0,by rw [h];norm_num⟩
  have ind (k : ℕ) (hk : k<p) (hd : ¬ r ∣ k) : ∃ x : ZMod p, x^3=k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases lt_trichotomy k r with h|h|h
      · exact small k h
      · exact (hd (dvd_of_eq h.symm)).elim
      obtain ⟨⟨a,b,hab⟩,⟨u,v,huv⟩⟩ := steps pr small k h hd
        (fun i hi => ih i hi (hi.trans hk))
      obtain ⟨z,hz|hz|hz⟩ := classes hp hm hr non (k:ZMod p)
      · exact ⟨z,hz⟩
      · exact (bad ⟨u,z*v,by rw [mul_pow,←mul_assoc,hz,huv]⟩).elim
      have nz : z≠0 := by
        intro hy
        rw [hy,zero_pow (by decide : 3≠0),mul_zero] at hz
        have eq := (ZMod.natCast_eq_zero_iff k p).mp hz.symm
        exact (Nat.not_le.mpr hk) (Nat.le_of_dvd (h0.trans h) eq)
      exfalso
      apply bad
      refine ⟨a/z,b/z,?_⟩
      rw [div_pow,div_pow,←mul_div_assoc,←add_div,hab,←hz]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ nz)
  have pp : p.Prime := Fact.out
  have nd : ¬ r ∣ p := fun h => (pp.eq_one_or_self_of_dvd _ h).elim pr.ne_one hrp.ne
  obtain ⟨x,hx⟩ := ind _ (Nat.sub_lt pp.pos h0)
    (fun h => nd ((Nat.dvd_sub_iff_left hrp.le (dvd_refl r)).mp h))
  rw [Nat.cast_sub hrp.le,ZMod.natCast_self] at hx
  exact non ⟨-x,by linear_combination -hx⟩

theorem noncube {c : ZMod p} (non : ¬ ∃ a : ZMod p, a^3=c) (n : ZMod p) :
    ∃ x y : ZMod p, x^3+c*y^3=n := by
  have pp : p.Prime := Fact.out
  have pp2 := pp.two_le
  have p3 : p≠3 := by
    intro he
    subst p
    exact non ⟨c,ZMod.pow_card c⟩
  have mod3 : p%3≠0 := by
    intro hd
    exact p3 ((pp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide)).symm
  have hc : c≠0 := fun h => non ⟨0,by rw [h];norm_num⟩
  have hp : p-1=3*(p/3) := by
    by_contra h
    apply non
    refine ⟨c^((2*p-1)/3),?_⟩
    rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one hc]
    simp
  have hm : 0<p/3 := by omega
  obtain ⟨r,pr,hrp,hrnc,small⟩ := first non
  have hr : (r:ZMod p)≠0 := fun h => hrnc ⟨0,by rw [h];norm_num⟩
  have allr (z : ZMod p) : ∃ x y : ZMod p, x^3+r*y^3=z := by
    obtain ⟨d,hd|hd|hd⟩ := classes hp hm hr hrnc z
    · exact ⟨d,0,by simpa using hd⟩
    · exact ⟨0,d,by simpa using hd⟩
    obtain ⟨u,v,huv⟩ := at_square hp hm pr hrp hrnc small
    exact ⟨u*d,v*d,by linear_combination d^3*huv+hd⟩
  obtain ⟨a,ha|ha|ha⟩ := classes hp hm hr hrnc c
  · exact (non ⟨a,ha⟩).elim
  · have h0 : a≠0 := fun h => hc (by rw [←ha,h];simp)
    obtain ⟨x,y,hxy⟩ := allr n
    exact ⟨x,y/a,by rw [←ha];field_simp;linear_combination hxy⟩
  · have h0 : a≠0 := fun h => hc (by rw [←ha,h];simp)
    obtain ⟨x,y,hxy⟩ := allr (r*n)
    exact ⟨y,x/(r*a),by rw [←ha];field_simp;linear_combination hxy⟩

theorem all (hp : p≠7) (c n : ZMod p) (hc : c≠0) :
    ∃ x y : ZMod p, x^3+c*y^3=n := by
  by_cases h : ∃ a : ZMod p, a^3=c
  · obtain ⟨a,ha⟩ := h
    have h0 : a≠0 := fun h => hc (by rw [←ha,h];simp)
    obtain ⟨x,y,hxy⟩ := MAHall.two_cubes hp n
    exact ⟨x,y/a,by rw [←ha];field_simp;linear_combination hxy⟩
  · exact noncube h n

#print axioms noncube
#print axioms all

end ThreeCubesResearch.Dec27GE.Diagonal
