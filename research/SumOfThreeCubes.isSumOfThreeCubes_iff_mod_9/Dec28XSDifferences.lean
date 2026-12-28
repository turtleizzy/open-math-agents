import Dec28XSWeights

/-! A uniform lower bound for a dyadic square root on a short progression. -/
namespace ThreeCubesResearch.XS
namespace Differences

variable {a b x y q : ℤ} {e : Prop}

theorem Sharp.relax (h : Sharp a x) (e : Prop) : Weight e a x := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨u,rfl,fun _ => hu trivial⟩

theorem Weight.change (h : Weight e a x) (d : 2*a ∣ y-x) : Weight e a y := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,hv⟩ := d
  exact ⟨u+2*v,by linear_combination hv,fun he => by specialize hu he; omega⟩

theorem Weight.sub (h : Weight e a x) (d : 2*a ∣ y) : Weight e a (y-x) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl⟩ := d
  exact ⟨2*v-u,by ring,fun he => by specialize hu he; omega⟩

theorem Weight.cancel {L j : ℕ} (hy : Sharp 2 y)
    (h : Weight e (2*((2:ℤ)^L)^j) (x*y)) : Weight e (((2:ℤ)^L)^j) x := by
  obtain ⟨v,rfl,hv⟩ := hy
  specialize hv trivial
  have d : ((2:ℤ)^L)^j ∣ x := by
    rw [←pow_mul]
    apply Int.prime_two.pow_dvd_of_dvd_mul_right (b:=v) (L*j) (by omega)
    apply (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp
    rw [pow_mul,show 2*(x*v)=x*(2*v) by ring]
    exact h.dvd
  obtain ⟨u,rfl⟩ := d
  refine ⟨u,rfl,?_⟩
  intro he
  obtain ⟨w,hw,hw'⟩ := h
  specialize hw' he
  have eq : u*v=w := by
    apply mul_left_cancel₀ (show (2:ℤ)*(2^L)^j≠0 by positivity)
    linear_combination hw
  rw [←eq,Int.mul_emod,hv,mul_one,Int.emod_emod] at hw'
  exact hw'

theorem Sharp.half_add (ha : a ≠ 0) (hx : Sharp a x) (hy : Sharp a y)
    (h : e → 4*a ∣ y-x) : Weight e (2*a) (y+x) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  specialize hu trivial
  specialize hv trivial
  obtain ⟨w,hw⟩ : (2:ℤ)∣v+u := by omega
  refine ⟨w,by linear_combination a*hw,?_⟩
  intro he
  obtain ⟨t,ht⟩ := h he
  have eq : v-u=4*t := by
    apply mul_left_cancel₀ ha
    linear_combination ht
  omega

theorem D_dvd {f : ℕ → ℤ} (h : ∀ i, a ∣ f i) (k : ℕ) (i : ℕ) : a ∣ D k f i := by
  induction k generalizing i with
  | zero => exact h _
  | succ k ih => rw [D_succ]; exact dvd_sub (ih _) (ih _)

theorem D_constant {f : ℕ → ℤ} (h : ∀ i, a ∣ f i-b) (k : ℕ) (hk : 0 < k) (i : ℕ) :
    a ∣ D k f i := by
  cases k with
  | zero => omega
  | succ k =>
    apply D_dvd (f:=diff f)
    intro t
    simpa [diff] using dvd_sub (h (t+1)) (h t)

theorem four_sum {x y : ℤ} (hx : x%4=1) (hy : y%4=1) : Sharp 2 (x+y) := by
  obtain ⟨t,ht⟩ : (2:ℤ)∣x+y := by omega
  exact ⟨t,ht,by omega⟩

theorem square_differences (d : ℕ → ℤ) {L m : ℕ} (hL : 2 ≤ L) (od : ∀ i, d i%4=1)
    (B : ℤ) (hb : B%2=1)
    (hs : ∀ i, 4*((2:ℤ)^L)^m ∣ d (i+1)^2-d i^2-2*2^L*B)
    (k : ℕ) (hk : k ≤ m) (i : ℕ) :
    Sharp (((2:ℤ)^L)^k) (D k d i) := by
  let q := (2:ℤ)^L
  let g := fun j => shift d j+d j
  let f := fun j => diff d j*g j
  have sg (t : ℕ) : Sharp 2 (g t) := four_sum (od _) (od _)
  have ds (t : ℕ) : 4*q^m ∣ f t-2*q*B := by
    rw [show f t=d (t+1)^2-d t^2 by simp only [f,g,diff,shift]; ring]
    exact hs _
  induction k using Nat.strong_induction_on generalizing i with
  | h j ih =>
    match j with
    | 0 =>
      rw [pow_zero,D]
      exact ⟨d i,by ring,fun _ => by have := od i; omega⟩
    | k+1 =>
      by_cases hzero : k=0
      · subst k
        apply Weight.cancel (y:=g i) (sg i)
        have h : Sharp (2*q^1) (2*q*B) := ⟨B,by ring,fun _ => hb⟩
        apply h.change
        rw [show 2*(2*q^1)=4*q^1 by ring]
        exact (mul_dvd_mul_left _ (pow_dvd_pow q hk)).trans (ds i)
      have kp : 0 < k := by omega
      have df (t : ℕ) : 2*(2*q^(k+1)) ∣ D k f t := by
        rw [show 2*(2*q^(k+1))=4*q^(k+1) by ring]
        exact (mul_dvd_mul_left _ (pow_dvd_pow _ hk)).trans (D_constant ds k kp t)
      have deduce (e : Prop) (hyp : e → ∀ t, q^(k+1) ∣ D (k+1) d t) (t : ℕ) :
          Weight e (q^(k+1)) (D (k+1) d t) := by
        have hx (j : ℕ) (hj : j<k) (u : ℕ) :
            Weight e (q*q^j) (D j (diff d) u) := by
          rw [←pow_succ']
          exact (ih (j+1) (by omega) (by omega) u).relax _
        have hy (j : ℕ) (hj : j≤k) (u : ℕ) :
            Weight e (2*q^j) (D j g u) := by
          dsimp only [g]
          rw [D_sum,D_shift]
          have h0 := ih j (by omega) (by omega)
          apply Sharp.half_add (by dsimp [q]; positivity) (h0 u) (h0 (u+1))
          intro he
          have hq : (4:ℤ)∣q := pow_dvd_pow (2:ℤ) hL
          apply (mul_dvd_mul_right hq (q^j)).trans
          rw [←D_succ,←pow_succ']
          rcases hj.eq_or_lt with rfl|hlt
          · exact hyp he _
          · exact (ih (j+1) (by omega) (by omega) u).dvd
        have hr := remainder k kp (diff d) g hx hy t
        rw [show q*2*q^k=2*q^(k+1) by ring] at hr
        have hp := hr.sub (df t)
        change Weight e _ (D k f t-(D k f t-D k (diff d) t*g (t+k))) at hp
        rw [sub_sub_cancel] at hp
        exact Weight.cancel (sg _) hp
      exact deduce True (fun _ u => (deduce False (fun h => h.elim) u).dvd) i

#print axioms square_differences
end Differences
end ThreeCubesResearch.XS
