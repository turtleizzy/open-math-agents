import Dec26MAHallSum

/-! The binary cubic X³+2Y³ represents all finite prime field elements.
For a noncube 2 an additive induction on odd numbers suffices. -/

namespace ThreeCubesResearch.Dec27GE.Colours

variable {p m : ℕ} [Fact p.Prime]

private theorem three_classes (hp : p-1=3*m) (hm : 0<m)
    (h2 : (2:ZMod p)≠0) (non : ¬ ∃ a : ZMod p, a^3=2) (x : ZMod p) :
    ∃ a : ZMod p, a^3=x ∨ 2*a^3=x ∨ 4*a^3=x := by
  by_cases hz : x=0
  · exact ⟨0,Or.inl (by simp [hz])⟩
  have hp3 (u : ZMod p) (hu : u≠0) : (u^m)^3=1 := by
    rw [←pow_mul,mul_comm,←hp,ZMod.pow_card_sub_one_eq_one hu]
  have h : ((2:ZMod p)^m)^2+2^m+1=0 := by
    have ht : (2:ZMod p)^m≠1 := fun hh => non (MAHall.cube_of_pow hp hm hh)
    apply (mul_eq_zero.mp (show ((2:ZMod p)^m-1)*((2^m)^2+2^m+1)=0 by
      linear_combination hp3 2 h2)).resolve_left (sub_ne_zero.mpr ht)
  have f : (x^m-1)*(x^m-2^m)*(x^m-(2^m)^2)=0 := by
    linear_combination hp3 x hz + (x^m-1)*hp3 2 h2 - (x^m-1)*x^m*h
  rcases mul_eq_zero.mp f with h' | h'
  · rcases mul_eq_zero.mp h' with ha | ha
    · obtain ⟨a,ha'⟩ := MAHall.cube_of_pow hp hm (sub_eq_zero.mp ha)
      exact ⟨a,Or.inl ha'⟩
    · have e : (x/2)^m=1 := by
        rw [div_pow,sub_eq_zero.mp ha,div_self (pow_ne_zero _ h2)]
      obtain ⟨a,ha'⟩ := MAHall.cube_of_pow hp hm e
      exact ⟨a,Or.inr (Or.inl (by rw [ha'];field_simp))⟩
  · have h4 : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2^2 by norm_num]; exact pow_ne_zero _ h2
    have eq : x^m=(4:ZMod p)^m := by
      rw [show (4:ZMod p)=2^2 by norm_num,←pow_mul,mul_comm,pow_mul]
      exact sub_eq_zero.mp h'
    have e : (x/4)^m=1 := by
      rw [div_pow,eq,div_self (pow_ne_zero _ h4)]
    obtain ⟨a,ha'⟩ := MAHall.cube_of_pow hp hm e
    exact ⟨a,Or.inr (Or.inr (by rw [ha'];field_simp))⟩

private theorem odd_step
    (classes : ∀ x : ZMod p, ∃ a : ZMod p, a^3=x ∨ 2*a^3=x ∨ 4*a^3=x)
    (bad : ¬ ∃ u v : ZMod p, u^3+2*v^3=4)
    (x : ZMod p) (ha : ∃ a : ZMod p, a^3+2=x) (hb : ∃ b : ZMod p, b^3+4=x) :
    ∃ c : ZMod p, c^3=x := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc|hc|hc⟩ := classes x
  · exact ⟨c,hc⟩
  · exact (bad ⟨-b,c,by linear_combination hc-hb⟩).elim
  · by_cases h : c=0
    · exact ⟨0,by simpa [h] using hc⟩
    apply (bad ⟨a/c,1/c,?_⟩).elim
    rw [div_pow,div_pow,one_pow,←mul_div_assoc,mul_one,←add_div,ha,←hc]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ h)

private theorem four (hp : p-1=3*m) (hm : 0<m)
    (h2 : (2:ZMod p)≠0) (non : ¬ ∃ a : ZMod p, a^3=2) :
    ∃ u v : ZMod p, u^3+2*v^3=4 := by
  by_contra bad
  have step := odd_step (three_classes hp hm h2 non) bad
  have odd (i : ℕ) : (∃ c : ZMod p, c^3=2*i+1) ∧ (∃ d : ZMod p, d^3=2*i+3) := by
    induction i with
    | zero =>
      constructor
      · exact ⟨1,by norm_num⟩
      · apply step
        · exact ⟨1,by norm_num⟩
        · exact ⟨-1,by norm_num⟩
    | succ i ih =>
      obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := ih
      push_cast
      refine ⟨⟨d,by linear_combination hd⟩,step _ ⟨d,?_⟩ ⟨c,?_⟩⟩
      · linear_combination hd
      · linear_combination hc
  have pp : p.Prime := Fact.out
  have p2 : p≠2 := by omega
  obtain ⟨i,hi⟩ := pp.odd_of_ne_two p2
  obtain ⟨d,hd⟩ := (odd i).2
  apply non
  refine ⟨d,?_⟩
  have hz : (2:ZMod p)*i+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      using (show ((2*i+1:ℕ):ZMod p)=0 by rw [←hi,ZMod.natCast_self])
  linear_combination hd+hz

private theorem three : ∀ n : ZMod 3, ∃ x y : ZMod 3, x^3+2*y^3=n := by decide

private theorem seven : ∀ a : ZMod 7, a^3≠2 := by decide

theorem all_two_plus (n : ZMod p) : ∃ x y : ZMod p, x^3+2*y^3=n := by
  have pp : p.Prime := Fact.out
  have pp2 := pp.two_le
  by_cases p3 : p=3
  · subst p
    exact three n
  have mod3 : p%3≠0 := by
    intro hd
    exact p3 ((pp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide)).symm
  by_cases h : p%3=1
  · have hp : p-1=3*(p/3) := by omega
    have hm : 0<p/3 := by omega
    have h2 : (2:ZMod p)≠0 := by
      intro e
      have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
      have := Nat.le_of_dvd (by decide : 0<2) d
      omega
    by_cases non : ∃ a : ZMod p, a^3=2
    · obtain ⟨a,ha⟩ := non
      have na : a≠0 := fun hz => h2 (by rw [←ha,hz];norm_num)
      have p7 : p≠7 := by
        intro he
        subst p
        exact seven a ha
      obtain ⟨x,y,hxy⟩ := MAHall.two_cubes p7 n
      exact ⟨x,y/a,by rw [←ha,div_pow];field_simp;linear_combination hxy⟩
    obtain ⟨a,ha|ha|ha⟩ := three_classes hp hm h2 non n
    · exact ⟨a,0,by simpa using ha⟩
    · exact ⟨0,a,by simpa using ha⟩
    · obtain ⟨u,v,huv⟩ := four hp hm h2 non
      exact ⟨u*a,v*a,by linear_combination a^3*huv+ha⟩
  by_cases hn : n=0
  · exact ⟨0,0,by simp [hn]⟩
  refine ⟨n^((2*p-1)/3),0,?_⟩
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
    ZMod.pow_card_sub_one_eq_one hn]
  simp

#print axioms all_two_plus

end ThreeCubesResearch.Dec27GE.Colours
