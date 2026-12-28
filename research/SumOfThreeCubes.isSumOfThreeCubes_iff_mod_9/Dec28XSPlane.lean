import Dec28XSArithmetic

/-!
Two independent short directions have a normal of length at most eight
in every component. At their common tangent the three squared coordinates
are rational. Recover rational coordinates or a cancelling pair, then use
the small normal to control denominators.
-/
namespace ThreeCubesResearch.XS

theorem radical {x y z : ℚ_[2]} {n : ℤ} (hn : n ≠ 0)
    (hx : RatValue (x^2)) (hy : RatValue (y^2)) (hz : RatValue (z^2))
    (hxy : x+y ≠ 0) (hxz : x+z ≠ 0) (h : x+y+z=n) : RatValue x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  let r : ℚ := (n:ℚ)^2+a-b-c
  have e : (r:ℚ_[2])=2*(x+y)*(x+z) := by
    dsimp [r]
    push_cast
    rw [ha,hb,hc,← h]
    ring
  have nz : (r:ℚ_[2]) ≠ 0 := by rw [e]; exact mul_ne_zero (mul_ne_zero (by norm_num) hxy) hxz
  have nn : (n:ℚ_[2]) ≠ 0 := by exact_mod_cast hn
  refine ⟨(r^2+4*(n:ℚ)^2*a-4*b*c)/(4*r*n),?_⟩
  push_cast
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) nz) nn)]
  rw [e,ha,hb,hc,← h]
  ring

theorem root_ratio {x : ℚ_[2]} (h2 : RatValue (x^2))
    (h3 : RatValue (x^3)) : RatValue x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx]; simp⟩
  obtain ⟨a,ha⟩ := h2
  obtain ⟨b,hb⟩ := h3
  refine ⟨b/a,?_⟩
  rw [Rat.cast_div, ha, hb, div_eq_iff (pow_ne_zero 2 hx)]
  ring

theorem root_radical {x y z : ℚ_[2]} {n : ℤ} (hn : n ≠ 0)
    (hx : RatValue (x^2)) (hy : RatValue (y^2)) (hz : RatValue (z^2))
    (hxy : x^3+y^3 ≠ 0) (hxz : x^3+z^3 ≠ 0)
    (h : x^3+y^3+z^3=n) : RatValue x := by
  have aux (u : ℚ_[2]) (hu : RatValue (u^2)) : RatValue ((u^3)^2) := by
    obtain ⟨a,ha⟩ := hu
    exact ⟨a^3, by rw [Rat.cast_pow, ha]; ring⟩
  exact root_ratio hx (radical hn (aux x hx) (aux y hy) (aux z hz) hxy hxz h)

theorem single {x : ℚ_[2]} {n : ℤ} (dx : DInt x)
    (hx : RatValue (x^2)) (h : x^3=n) : Represented n := by
  have r := root_ratio hx ⟨n,by rw [Rat.cast_intCast, h]⟩
  have m : ZInt x := recover_cube dx r (f:=1) (n:=n) (by decide) (by decide)
    (by rw [h]; simp)
  obtain ⟨a,rfl⟩ := m
  have h' : a^3=n := by exact_mod_cast h
  exact ⟨a,0,0,by simp [h']⟩

theorem relative {x y : ℚ_[2]} {n a b S : ℤ}
    (hn : n ≠ 0) (hs : S ≠ 0)
    (ha : a ≠ 0) (hb : |b| ≤ 8) (hmin : b=0 ∨ |a| ≤ |b|)
    (hx : RatValue x) (hy : RatValue y)
    (ex : (S:ℚ_[2])*x^2=n*a) (ey : (S:ℚ_[2])*y^2=n*b) :
    ∃ r : ℤ, |r| ≤ 2 ∧ y=r*x := by
  have ns : (S:ℚ_[2])≠0 := by exact_mod_cast hs
  rcases hmin with hzero|hle
  · rw [hzero,Int.cast_zero,mul_zero] at ey
    have hy0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ey).resolve_left ns)
    exact ⟨0,by decide,by rw [hy0]; simp⟩
  have xn : x≠0 := by
    intro h
    have nz : (n:ℚ_[2])*a≠0 := by exact_mod_cast mul_ne_zero hn ha
    exact nz (by rw [← ex, h]; simp)
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  have eq : (a:ℚ)*t^2=b*q^2 := by
    apply Rat.cast_injective (α:=ℚ_[2])
    push_cast
    apply mul_left_cancel₀ ns
    linear_combination (a:ℚ_[2])*ey - (b:ℚ_[2])*ex
  obtain ⟨r,hr,he⟩ := ratio q t (by exact_mod_cast xn) ha hle hb eq
  exact ⟨r,hr,by exact_mod_cast he⟩

theorem minimal {x y z : ℚ_[2]} {n a b c S : ℤ} (hn : n ≠ 0) (hs : S ≠ 0)
    (ha : a ≠ 0) (hb : |b| ≤ 8) (hc : |c| ≤ 8)
    (hminb : b=0 ∨ |a| ≤ |b|) (hminc : c=0 ∨ |a| ≤ |c|)
    (dx : DInt x) (hx : RatValue x) (hy : RatValue y) (hz : RatValue z)
    (ex : (S:ℚ_[2])*x^2=n*a) (ey : (S:ℚ_[2])*y^2=n*b)
    (ez : (S:ℚ_[2])*z^2=n*c) (h : x^3+y^3+z^3=n) : Represented n := by
  obtain ⟨r,hr,rfl⟩ := relative hn hs ha hb hminb hx hy ex ey
  obtain ⟨s,hs',rfl⟩ := relative hn hs ha hc hminc hx hz ex ez
  let f := (1:ℤ)^3+r^3+s^3
  have hf : |f| ≤ 24 := cube_bound (by decide) hr hs'
  have eq : (f:ℚ_[2])*x^3=n := by
    dsimp [f]
    push_cast
    linear_combination h
  have nf : f ≠ 0 := by
    intro he
    rw [he,Int.cast_zero,zero_mul] at eq
    exact hn (by exact_mod_cast eq.symm)
  obtain ⟨u,rfl⟩ := recover_cube dx hx nf hf eq
  exact ⟨u,r*u,s*u,by exact_mod_cast h⟩

theorem normal {x y z : ℚ_[2]} {n a b c S : ℤ} (hn : n ≠ 0)
    (ha : |a| ≤ 8) (hb : |b| ≤ 8) (hc : |c| ≤ 8)
    (nonzero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (dx : DInt x) (dy : DInt y) (dz : DInt z)
    (ex : (S:ℚ_[2])*x^2=n*a) (ey : (S:ℚ_[2])*y^2=n*b)
    (ez : (S:ℚ_[2])*z^2=n*c) (h : x^3+y^3+z^3=n) : Represented n := by
  have hs : S ≠ 0 := by
    intro e
    have nn : (n:ℚ_[2])≠0 := by exact_mod_cast hn
    simp only [e, Int.cast_zero, zero_mul] at ex ey ez
    have kill {k : ℤ} (d : 0=(n:ℚ_[2])*k) : k=0 := by
      exact_mod_cast (mul_eq_zero.mp d.symm).resolve_left nn
    exact nonzero.elim (· (kill ex)) (fun d => d.elim (· (kill ey)) (· (kill ez)))
  have rational (u : ℚ_[2]) (k : ℤ) (he : (S:ℚ_[2])*u^2=n*k) : RatValue (u^2) := by
    refine ⟨(n:ℚ)*k/S,?_⟩
    push_cast
    rw [div_eq_iff (by exact_mod_cast hs : (S:ℚ_[2])≠0), mul_comm (u^2)]
    exact he.symm
  have sx := rational x a ex
  have sy := rational y b ey
  have sz := rational z c ez
  by_cases xy : x^3+y^3=0
  · exact single dz sz (by rw [xy,zero_add] at h; exact h)
  by_cases xz : x^3+z^3=0
  · exact single dy sy (by linear_combination h-xz)
  by_cases yz : y^3+z^3=0
  · exact single dx sx (by linear_combination h-yz)
  have hy' : y^3+z^3+x^3=n := by linear_combination h
  have hz' : z^3+x^3+y^3=n := by linear_combination h
  have rx := root_radical hn sx sy sz xy xz h
  have ry := root_radical hn sy sz sx yz (by rwa [add_comm]) hy'
  have rz := root_radical hn sz sx sy (by rwa [add_comm]) (by rwa [add_comm]) hz'
  have pick :
      (a≠0 ∧ (b=0 ∨ |a|≤|b|) ∧ (c=0 ∨ |a|≤|c|)) ∨
      (b≠0 ∧ (c=0 ∨ |b|≤|c|) ∧ (a=0 ∨ |b|≤|a|)) ∨
      (c≠0 ∧ (a=0 ∨ |c|≤|a|) ∧ (b=0 ∨ |c|≤|b|)) := by omega
  rcases pick with ⟨a',ab,ac⟩|⟨b',bc,ba⟩|⟨c',ca,cb⟩
  · exact minimal hn hs a' hb hc ab ac dx rx ry rz ex ey ez h
  · exact minimal hn hs b' hc ha bc ba dy ry rz rx ey ez ex hy'
  · exact minimal hn hs c' ha hb ca cb dz rz rx ry ez ex ey hz'

/-- The rank-two part of the short-direction criterion. -/
theorem plane {x y z : ℚ_[2]} {n a b c p q r U V W : ℤ} (hn : n ≠ 0)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2)
    (hp : |p| ≤ 2) (hq : |q| ≤ 2) (hr : |r| ≤ 2)
    (indep : b*r-c*q ≠ 0 ∨ c*p-a*r ≠ 0 ∨ a*q-b*p ≠ 0)
    (dx : DInt x) (dy : DInt y) (dz : DInt z)
    (ev : a*x^2+b*y^2+c*z^2=0) (ew : p*x^2+q*y^2+r*z^2=0)
    (e : U*x^2+V*y^2+W*z^2=n) (h : x^3+y^3+z^3=n) : Represented n := by
  let S := (b*r-c*q)*U+(c*p-a*r)*V+(a*q-b*p)*W
  refine normal (S:=S) hn (cross_bound hb hr hc hq) (cross_bound hc hp ha hr)
    (cross_bound ha hq hb hp) indep dx dy dz ?_ ?_ ?_ h
  · dsimp [S]
    push_cast
    linear_combination
      ((b:ℚ_[2])*r-c*q)*e + (q*(W:ℚ_[2])-r*V)*ev + (c*(V:ℚ_[2])-b*W)*ew
  · dsimp [S]
    push_cast
    linear_combination
      ((c:ℚ_[2])*p-a*r)*e + (r*(U:ℚ_[2])-p*W)*ev + (a*(W:ℚ_[2])-c*U)*ew
  · dsimp [S]
    push_cast
    linear_combination
      ((a:ℚ_[2])*q-b*p)*e + (p*(V:ℚ_[2])-q*U)*ev + (b*(U:ℚ_[2])-a*V)*ew

#print axioms normal
#print axioms plane
end ThreeCubesResearch.XS
