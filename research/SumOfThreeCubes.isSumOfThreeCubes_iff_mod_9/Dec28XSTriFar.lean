import Dec28XSTriMove
import Dec28XSTriProtected
import Dec28XSTriSecond

/-! Three nearby tangent shifts suffice to isolate a square root with room
for the common shift at all later balanced ternary depths. -/
namespace ThreeCubesResearch.XS.Tri.Curve

theorem some_far (f : Curve) {s : ℕ} (hs : 0<s)
    (qQ : (3:ℤ)^(2*s+1)∣f.Q^2) (qA : (3:ℤ)^(2*s+1)∣f.Q*3^s) :
    ∃ (h : ℤ) (t : ℤ_[3]), |h|≤4*3^s ∧
      2*(f.X h:ℤ_[3])*t^2=f.V h ∧
      8*|(digits t).val (2*s+1)|+3^(2*s)≤12*3^(2*s) := by
  obtain ⟨k,p,q,a⟩ := f.initial
  let A := (3:ℤ)^s
  let l := 2*s+1
  have pa : 1≤A := one_le_pow₀ (by decide)
  have da : 3∣A := dvd_pow_self _ hs.ne'
  have e0 := f.square_mod a (dvd_zero 3)
  rw [add_zero] at e0
  have e1 := f.square_mod a da
  have e2 := f.square_mod a (dvd_add da da)
  rw [←add_assoc] at e2
  obtain ⟨t0,u0,w0⟩ := square_branch (f.unit _) e0
  obtain ⟨t1,u1,w1⟩ := square_branch (f.unit _) e1
  obtain ⟨t2,u2,w2⟩ := square_branch (f.unit _) e2
  have g := f.root_diff qQ qA (square_residue u0 l) (square_residue u1 l)
  have h := f.root_diff qQ qA (square_residue u1 l) (square_residue u2 l)
  have z : 0<l := by unfold l; omega
  obtain ⟨m,um,em⟩ := second_difference f.ux f.up (w0 l z) (w1 l z) (w2 l z) g h
  have small (t : ℤ_[3]) : 2*|(digits t).val l|<3*3^(2*s) := by
    rw [←pow_succ']
    exact (digits t).centered _
  rcases margin (by positivity) (small t0) (small t1) (small t2) um em with h0|h1|h2
  · exact ⟨k,t0,by rw [abs_le]; change - (4*A)≤k ∧ k≤4*A; omega,u0,h0⟩
  · exact ⟨k+A,t1,by rw [abs_le]; change - (4*A)≤k+A ∧ k+A≤4*A; omega,u1,h1⟩
  · exact ⟨k+A+A,t2,by rw [abs_le]; change - (4*A)≤k+A+A ∧ k+A+A≤4*A; omega,u2,h2⟩

theorem shifted_tail (f : Curve) {s r : ℕ} {K n : ℤ} (hs : 0<s)
    (qQ : (3:ℤ)^(2*s+1)∣f.Q^2) (qA : (3:ℤ)^(2*s+1)∣f.Q*3^s)
    (qR : f.Q^3=(3:ℤ)^(2*r)) (level : n=2*f.x^3+f.y^3+3*f.Q^3*f.v)
    (b : |f.x|≤K*f.Q^2) (d : |f.y|≤K*f.Q^2) (k : 0≤K)
    (slack : 8*(K+4+4*|f.l|) * f.Q^2*3^s<3^r*3^(2*s)) :
    Strong n (r+(2*s+1)) (r+1) := by
  obtain ⟨h,t,small,root,g⟩ := f.some_far hs qQ qA
  obtain ⟨u,v⟩ := f.size (by positivity) (one_le_pow₀ (by decide)) b d k small
  have a : 8*|f.X h|<3^r*3^(2*s) := by linarith
  have z : 8*|f.Y h|<3^r*3^(2*s) := by linarith
  refine protected_tail (z:=f.Y h) root (r:=r) (l:=2*s+1) ?_ ?_ ?_
  · rw [pow_add,pow_succ _ (2*s)]
    nlinarith only [z,abs_nonneg (f.Y h)]
  · rw [pow_succ _ (2*s)]
    have p := mul_le_mul_of_nonneg_left g (by positivity : (0:ℤ)≤3^r)
    nlinarith only [a,p]
  · rw [level,f.shift h,qR,pow_succ' _ (2*r)]

#print axioms some_far
#print axioms shifted_tail
end ThreeCubesResearch.XS.Tri.Curve
