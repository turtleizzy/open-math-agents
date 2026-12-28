import Dec27GEOrbitExact
import Dec27GEOrbitGap

/-! A single slope produces unbounded coprime pairs. At every requested
prime the fixed pair sum can be realized exactly over the p-adic integers. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

structure Row (n : ℤ) (M : ℕ) (a e H u p Z : ℤ) : Prop where
  large : H< |p|
  spread : H*p^2< |u|
  sign : u*p<0
  cop : IsCoprime u p
  marks : Aligned n M a e p u
  level : n=u^3+(a^3+1)*p^3-3*u*p*Z
  positive : 0<p^2-4*u*(a*u+a^2*p+Z)
  squares : ∀ (q : ℕ) [Fact q.Prime], q∣weight n M →
    IsSquare (((p^2-4*u*(a*u+a^2*p+Z):ℤ)):ℤ_[q])

variable {n u p a e H Z : ℤ} {M : ℕ}

theorem Row.neg (r : Row n M a e H u p Z) : Row (-n) M a (-e) H (-u) (-p) (-Z) := by
  have w : weight (-n) M=weight n M := by simp [weight]
  have d : (-p)^2-4*(-u)*(a*(-u)+a^2*(-p)+ -Z)=p^2-4*u*(a*u+a^2*p+Z) := by ring
  refine ⟨by simpa using r.large,by simpa using r.spread,by simpa using r.sign,
    r.cop.neg_neg,?_,by linear_combination -r.level,by rw [d];exact r.positive,?_⟩
  · intro q hq dq
    rw [w] at dq
    have c := r.marks q hq dq
    rw [show -n-(a^3+1)*(-e)= -(n-(a^3+1)*e) by ring]
    exact ⟨c.1.neg,c.2.neg⟩
  · rw [w,d]
    exact r.squares

theorem rows_pos (hn : 1<n) (h4 : n%9≠4) (h5 : n%9≠5) (hm : 0<M) :
    ∃ a e : ℤ, 4≤a ∧ (e=1 ∨ e= -1) ∧ ∀ H : ℤ, ∃ u p Z : ℤ, Row n M a e H u p Z := by
  obtain ⟨e,he,hN⟩ := sign_exists h4 h5
  obtain ⟨a,ha,h,t⟩ := family hn hm he hN
  refine ⟨a,e,ha,he,?_⟩
  intro H
  let R := max H (max (n^2) (a+2))
  have c : 0≤R := by unfold R;omega
  obtain ⟨r,p,u,K,L,j,g⟩ := t R c
  have hb : 2≤a^3+1 := by
    have x := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) ha 3
    norm_num at x
    omega
  obtain ⟨large,spread,sg,np,up⟩ := grow (a:=a) hn j hb (by unfold R;omega) (by unfold R;omega)
  obtain ⟨Z,l⟩ := level he hN h g j.pair.dvd
  have le : H≤R := le_max_left _ _
  exact ⟨u,p,Z,le.trans_lt large,
    (mul_le_mul_of_nonneg_right le (sq_nonneg p)).trans_lt spread,
    sg,j.pair.cop,g,l,delta np up sg l,local_square he h g l⟩

theorem rows (hn : 1< |n|) (h4 : n%9≠4) (h5 : n%9≠5) (hm : 0<M) :
    ∃ a e : ℤ, 4≤a ∧ (e=1 ∨ e= -1) ∧ ∀ H : ℤ, ∃ u p Z : ℤ, Row n M a e H u p Z := by
  by_cases pos : 1<n
  · exact rows_pos pos h4 h5 hm
  rw [lt_abs] at hn
  obtain ⟨a,e,ha,he,t⟩ := rows_pos (n:=-n) (by omega) (by omega) (by omega) hm
  refine ⟨a,-e,ha,by omega,?_⟩
  intro H
  obtain ⟨u,p,Z,r⟩ := t H
  exact ⟨-u,-p,-Z,by simpa only [neg_neg] using r.neg⟩

theorem Row.square (r : Row n M a e H u p Z)
    (q : ℕ) [Fact q.Prime] (dq : q∣weight n M ∨ (q:ℤ)∣u) :
    IsSquare (((p^2-4*u*(a*u+a^2*p+Z):ℤ)):ℤ_[q]) := by
  rcases dq with d|d
  · exact r.squares q d
  by_cases h : q=2
  · apply r.squares
    rw [h]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2∣6) _) _) _
  have pr : q.Prime := Fact.out
  have ge := pr.two_le
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mpr d
  have ne : (p:ZMod q)≠0 := by
    intro z
    obtain ⟨s,t,b⟩ := r.cop
    have m := congrArg (fun i : ℤ => (i:ZMod q)) b
    push_cast at m
    simp [zero,z] at m
  exact root (by omega) (p:ZMod q) ne (by push_cast;simp [zero])

#print axioms rows
#print axioms Row.square
end ThreeCubesResearch.GURec.State.Shift.Orbit
