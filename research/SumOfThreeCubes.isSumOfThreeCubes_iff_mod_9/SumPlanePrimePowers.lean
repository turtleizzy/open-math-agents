import SumPlanePrimeDirections
import FinitePrimeChords

/-! All prime-power denominators on a fixed integral coordinate-sum plane
are controlled by one finite divisor problem when the pair-sum product
is integral and nonzero. The bound is uniform in the original triple. -/
namespace ThreeCubesResearch.SumPlanePrimePowers
open SumPlanePrimeDirections CubeDescentFamily

theorem divisors {p : ℤ} (pr : Prime p) {d s h u v w : ℤ} {e : ℕ}
    (pow : d=p^e) (ep : 0<e) (sum : u+v+w=2*s*d) (prod : u*v*w=h*d^3)
    (prim : ¬p∣u ∨ ¬p∣v ∨ ¬p∣w) :
    ∃a b k : ℤ,a∣h ∧ b∣h ∧ a*b*k=h ∧ ¬p∣a ∧ ¬p∣b ∧ eqn s a b k d=0 := by
  have pd : p∣d := pow ▸ dvd_pow_self _ ep.ne'
  have dn : d≠0 := pow ▸ pow_ne_zero _ pr.ne_zero
  have ps : p∣u+v+w := sum ▸ dvd_mul_of_dvd_right pd _
  have at_most (x y z : ℤ) (s : p∣x+y+z) (px : p∣x) (py : p∣y) : p∣z :=
    (dvd_add_right (dvd_add px py)).mp s
  have arrange (a b c : ℤ) (ha : ¬p∣a) (hb : ¬p∣b) (sum : a+b+c=2*s*d) (prod : a*b*c=h*d^3) :
      ∃k : ℤ,a∣h ∧ b∣h ∧ a*b*k=h ∧ eqn s a b k d=0 := by
    have cop := (pr.coprime_iff_not_dvd.mpr ha).mul_right (pr.coprime_iff_not_dvd.mpr hb)
    have cp : IsCoprime (d^3) (a*b) := pow ▸ cop.pow_left.pow_left
    obtain ⟨k,ck⟩ := cp.dvd_of_dvd_mul_left (show d^3∣a*b*c by rw [prod];exact dvd_mul_left ..)
    have eq : a*b*k=h := by
      apply mul_right_cancel₀ (pow_ne_zero 3 dn)
      rw [ck] at prod
      linear_combination prod
    exact ⟨k,⟨b*k,by rw [←eq];ring⟩,⟨a*k,by rw [←eq];ring⟩,eq,by dsimp [eqn];rw [ck] at sum;linear_combination sum⟩
  have lift (a b c : ℤ) (ha : ¬p∣a) (hb : ¬p∣b) (sum : a+b+c=2*s*d) (prod : a*b*c=h*d^3) :
      ∃a b k : ℤ,a∣h ∧ b∣h ∧ a*b*k=h ∧ ¬p∣a ∧ ¬p∣b ∧ eqn s a b k d=0 := by
    obtain ⟨k,aa,bb,f,t⟩ := arrange a b c ha hb sum prod
    exact ⟨a,b,k,aa,bb,f,ha,hb,t⟩
  by_cases a : p∣u
  · have b : ¬p∣v := fun b => prim.elim (fun h => h a) (fun t => t.elim (fun h => h b)
        (fun h => h (at_most _ _ _ ps a b)))
    have c : ¬p∣w := fun c => b (at_most u w v (by simpa [add_assoc,add_left_comm,add_comm] using ps) a c)
    exact lift v w u b c (by linear_combination sum) (by linear_combination prod)
  · by_cases b : p∣v
    · have c : ¬p∣w := fun c => a (at_most v w u (by simpa [add_assoc,add_left_comm,add_comm] using ps) b c)
      exact lift u w v a c (by linear_combination sum) (by linear_combination prod)
    · exact lift u v w a b sum prod

theorem bounded {s a b k d h : ℤ} (dp : 0<d) (hn : h≠0) (prod : a*b*k=h)
    (root : eqn s a b k d=0) : d^2≤4*|s| ∨ d^3≤4*|h| := by
  have kn : k≠0 := by intro eq;apply hn;rw [←prod,eq,mul_zero]
  have ak : (1:ℤ)≤|k| := by have := abs_pos.mpr kn;omega
  have da : a∣h := ⟨b*k,by rw [←prod];ring⟩
  have db : b∣h := ⟨a*k,by rw [←prod];ring⟩
  have ab (a : ℤ) (ha : a∣h) : |a|≤|h| := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr ha)))
  have l : k*d^3=2*s*d-(a+b) := by dsimp [eqn] at root;linear_combination root
  have lower : d^3≤|k*d^3| := by
    rw [abs_mul,abs_of_pos (pow_pos dp _)]
    simpa using mul_le_mul_of_nonneg_right ak (pow_nonneg dp.le 3)
  have tri : |2*s*d-(a+b)|≤|2*s*d|+|a+b| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (2*s*d) 0 (a+b)
  have hi := lower.trans ((congrArg abs l).le.trans tri)
  rw [abs_mul,abs_mul,abs_of_pos dp] at hi
  have hab := (abs_add_le a b).trans (add_le_add (ab a da) (ab b db))
  norm_num at hi
  by_contra! bad
  have big := mul_lt_mul_of_pos_right bad.1 dp
  nlinarith only [hi,hab,big,bad.2]

theorem for_point {p : ℕ} (pr : p.Prime) (e : ℕ) (ep : 0<e) (s h m : ℤ) (P : Vector)
    (prod : 3*h=s^3-m) (hn : h≠0) (cub : total P=m*((p:ℤ)^e)^3)
    (sum : P 0+P 1+P 2=s*(p:ℤ)^e) (prim : ∃i,¬(p:ℤ)∣P i) :
    ((p:ℤ)^e)^2≤4*|s| ∨ ((p:ℤ)^e)^3≤4*|h| := by
  let d := (p:ℤ)^e
  let u (i : Fin 3) := s*d-P i
  have pp := Nat.prime_iff_prime_int.mp pr
  have ps : u 0+u 1+u 2=2*s*d := by dsimp [u,d];linear_combination -sum
  have pe : u 0*u 1*u 2=h*d^3 := by
    have ei : u 0*u 1*u 2=(P 0+P 1)*(P 1+P 2)*(P 0+P 2) := by dsimp [u,d];rw [←sum];ring
    rw [ei]
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    dsimp [total] at cub
    have hs := congrArg (fun z : ℤ => z^3) sum
    dsimp [d] at *
    linear_combination hs-cub-((p:ℤ)^e)^3*prod
  have pd : (p:ℤ)∣s*d := dvd_mul_of_dvd_right (dvd_pow_self _ ep.ne') _
  have pu : ¬(p:ℤ)∣u 0 ∨ ¬(p:ℤ)∣u 1 ∨ ¬(p:ℤ)∣u 2 := by
    obtain ⟨i,hi⟩ := prim
    have n : ¬(p:ℤ)∣u i := fun yes => hi ((dvd_sub_right pd).mp yes)
    fin_cases i <;> tauto
  obtain ⟨a,b,k,_,_,fact,_,_,rt⟩ := divisors pp (show d=(p:ℤ)^e from rfl) ep ps pe pu
  have ppos : 0<(p:ℤ) := by exact_mod_cast pr.pos
  exact bounded (pow_pos ppos _) hn fact rt

#print axioms divisors
#print axioms bounded
#print axioms for_point
end ThreeCubesResearch.SumPlanePrimePowers
