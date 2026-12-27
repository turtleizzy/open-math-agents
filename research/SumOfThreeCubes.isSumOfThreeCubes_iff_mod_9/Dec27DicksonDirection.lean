import Dec27DicksonShape

/-! The simultaneous real and finite approximation theorem. -/

noncomputable section
namespace ThreeCubesResearch.Dickson
open Filter Topology
variable {n l m w r p s q t S x y z : ℤ}
variable {b : Base n l m w}

def direction (b : Base n l m w) (r p s q t : ℤ) : ℝ × ℝ × ℝ :=
  ((b.a:ℝ)/(↑(A n l w):ℝ)*((↑(P n l):ℝ)*↑(A n l t)/↑(top n l t)) /
      ((r:ℝ)/p*((s:ℝ)/q)),
   (b.b:ℝ)/(↑(B n l w):ℝ)*((↑(P n l):ℝ)*↑(B n l t)/↑(top n l t))*((r:ℝ)/p),
   (b.c:ℝ)/(↑(B n l (-w)):ℝ)*((↑(P n l):ℝ)*↑(B n l (-t))/↑(top n l t))*((s:ℝ)/q))

theorem direction_lim (b : Base n l m w) (r p s q : ℤ) :
    Tendsto (fun i : ℕ => direction b r p s q i) atTop
      (𝓝 (b.shape ((r:ℝ)/p,(s:ℝ)/q))) := by
  obtain ⟨a₁,a₂,a₃⟩ := b.chart.limits
  exact ((a₁.const_mul _).div_const _).prodMk_nhds
    (((a₂.const_mul _).mul_const _).prodMk_nhds ((a₃.const_mul _).mul_const _))

theorem ratio_of {A B d e v P T : ℤ}
    (he : A*d*x=B*e*v) (ht : P*S=T) (na : A≠0) (nd : d≠0) (np : P≠0) (ns : S≠0) :
    (x:ℝ)/S=(v:ℝ)/A*((P:ℝ)*B/T)*((e:ℝ)/d) := by
  have a : (A:ℝ)≠0 := by exact_mod_cast na
  have c : (d:ℝ)≠0 := by exact_mod_cast nd
  have p : (P:ℝ)≠0 := by exact_mod_cast np
  have s : (S:ℝ)≠0 := by exact_mod_cast ns
  have h := congrArg (fun x : ℤ => (x:ℝ)) he
  simp only [Int.cast_mul] at h
  rw [←ht,Int.cast_mul]
  field_simp
  linear_combination h

theorem Output.normalized (v : Pair b r p s q) (o : Output b r p s q t S x y z)
    (ns : S≠0) : ((x:ℝ)/S,(y:ℝ)/S,(z:ℝ)/S) = direction b r p s q t := by
  obtain ⟨na,nb,nc⟩ := b.numerators
  have hP := b.chart.bounds.1.ne'
  have hx := ratio_of o.first o.total na (mul_ne_zero v.one.non v.two.non) hP ns
  have hy := ratio_of o.second o.total nb v.one.pos.ne' hP ns
  have hz := ratio_of o.third o.total nc v.two.pos.ne' hP ns
  rw [hx,hy,hz]
  unfold direction
  simp only [Int.cast_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
  congr 1
  ring

theorem Pair.secure (v : Pair b r p s q) {D : Set (ℝ × ℝ × ℝ)}
    (hd : IsOpen D) (hv : b.shape ((r:ℝ)/p,(s:ℝ)/q) ∈ D) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∀ S x y z : ℤ, Output b r p s q i S x y z →
      ((x:ℝ)/S,(y:ℝ)/S,(z:ℝ)/S) ∈ D := by
  have e := (direction_lim b r p s q).eventually (hd.eventually_mem hv)
  apply eventually_atTop.mp
  filter_upwards [e,b.chart.growth 0] with i ei hi
  intro S x y z o
  rw [o.normalized v (abs_pos.mp (hi S o.total))]
  exact ei

theorem Chart.approximate (c : Chart n l w) (hm : m≠0) (h3 : 3∣m)
    {X Y Z : ℝ} (h : 3*X*Y*Z=1) {D : Set (ℝ × ℝ × ℝ)} (hd : IsOpen D)
    (hp : (X,Y,Z) ∈ D) (K : ℤ) :
    ∃ S x y z : ℤ, K < |S| ∧ Row n m S x y z ∧
      ((x:ℝ)/S,(y:ℝ)/S,(z:ℝ)/S) ∈ D := by
  obtain ⟨w',⟨b⟩⟩ := c.base_at hm h3
  obtain ⟨r,p,s,q,v,hv⟩ := b.direct h (hd.mem_nhds hp)
  obtain ⟨N,g⟩ := v.secure hd hv
  obtain ⟨J,j⟩ := eventually_atTop.mp (c.growth K)
  obtain ⟨i,hi,S,x,y,z,o⟩ := v.realize (max N J)
  exact ⟨S,x,y,z,j i (le_of_max_le_right hi) S o.total,o.row,
    g i (le_of_max_le_left hi) S x y z o⟩

theorem approximate (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    {X Y Z : ℝ} (h : 3*X*Y*Z=1) {D : Set (ℝ × ℝ × ℝ)} (hd : IsOpen D)
    (hp : (X,Y,Z) ∈ D) (K : ℤ) :
    ∃ S x y z : ℤ, K < |S| ∧ Row n m S x y z ∧
      ((x:ℝ)/S,(y:ℝ)/S,(z:ℝ)/S) ∈ D := by
  obtain ⟨l,t₀,c⟩ := chart hn h4 h5
  obtain ⟨S,x,y,z,hS,o,e⟩ := c.approximate (show 3*m ≠ 0 from mul_ne_zero (by decide) hm)
    (dvd_mul_right _ _) h hd hp K
  exact ⟨S,x,y,z,hS,⟨o.prod,o.sum.of_dvd (dvd_mul_left _ _),o.localSol⟩,e⟩

#print axioms approximate
end ThreeCubesResearch.Dickson
