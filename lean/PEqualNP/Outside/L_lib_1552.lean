import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1552
open PEqualNP.CircuitLowerBounds
open Classical

lemma getD_append_lt (w v : List Bool) (i : ℕ) (h : i < w.length) :
    (w ++ v).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_append_len (w : List Bool) (b : Bool) : (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepF w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, stepF]; omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepF w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (stepF w g) (by simp [stepF]; omega)]
    simp only [stepF]; exact getD_append_lt _ _ _ hi

lemma foldl_gate (gs : List Gate) (w : List Bool)
    (hr : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < w.length + j) :
    ∀ j < gs.length, (gs.foldl stepF w).getD (w.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval
        ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun i => (gs.foldl stepF w).getD i false) := by
  induction gs generalizing w with
  | nil => intro j hj; simp at hj
  | cons g gs ih =>
    intro j hj
    rcases j with _ | j
    · simp only [List.foldl_cons, List.getD_cons_zero, Nat.add_zero]
      have h0 : ∀ i ∈ g.inputs, i < w.length := by
        intro i hi
        have := hr 0 (by simp) i (by simpa using hi)
        simpa using this
      rw [foldl_getD_lt gs (stepF w g) w.length (by simp [stepF])]
      have e1 : (stepF w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp only [stepF]; exact getD_append_len _ _
      rw [e1]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [foldl_getD_lt gs (stepF w g) i (by have := h0 i hi; simp [stepF]; omega)]
      simp only [stepF]; exact (getD_append_lt _ _ _ (h0 i hi)).symm
    · simp only [List.foldl_cons, List.getD_cons_succ]
      have := ih (stepF w g) (by
        intro j' hj' i hi
        have := hr (j'+1) (by simpa using hj') i (by simpa using hi)
        simp [stepF]; omega) j (by simpa using hj)
      simpa [stepF, Nat.add_assoc, Nat.add_comm 1 j, Nat.add_left_comm] using this


open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (C : Circuit) (z : List Bool) (w : ℕ) : Bool := (C.wires z).getD w false

lemma val_input (C : Circuit) (z : List Bool) (i : ℕ) (hi : i < z.length) :
    val C z i = z.getD i false := foldl_getD_lt C.gates z i hi

lemma val_gate (C : Circuit) (z : List Bool) (n : ℕ) (hz : z.length = n) (hr : ReadsBack n C)
    (j : ℕ) (hj : j < C.size) :
    val C z (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (val C z)) := by
  have := foldl_gate C.gates z (by
    intro j' hj' i hi
    rw [hz]; exact hr j' hj' i hi) j hj
  rw [hz] at this
  exact this

inductive Reach (ch : ℕ → Finset ℕ) (r : ℕ) : ℕ → Prop
  | refl : Reach ch r r
  | step {u n : ℕ} : Reach ch r u → n ∈ ch u → Reach ch r n

lemma reach_le (ch : ℕ → Finset ℕ) (r : ℕ) (hch : ∀ u n, n ∈ ch u → n < u) {n : ℕ}
    (h : Reach ch r n) : n ≤ r := by
  induction h with
  | refl => exact le_refl _
  | step hu hn ih => have := hch _ _ hn; omega

open Classical in
noncomputable def zset (ch : ℕ → Finset ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).filter (Reach ch r)

lemma mem_zset (ch : ℕ → Finset ℕ) (r : ℕ) (hch : ∀ u n, n ∈ ch u → n < u) (n : ℕ) :
    n ∈ zset ch r ↔ Reach ch r n := by
  classical
  unfold zset
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by have := reach_le ch r hch h; omega, h⟩

lemma card_zset (ch : ℕ → Finset ℕ) (r : ℕ) (hch : ∀ u n, n ∈ ch u → n < u) :
    (zset ch r).card ≤ 1 + ∑ u ∈ zset ch r, (ch u).card := by
  classical
  set Z := zset ch r with hZ
  have hr : r ∈ Z := (mem_zset ch r hch r).2 Reach.refl
  have h1 : (Z.erase r).card ≤ (Z.sigma (fun u => ch u)).card := by
    have : Z.erase r ⊆ (Z.sigma (fun u => ch u)).image (fun p => p.2) := by
      intro n hn
      rw [Finset.mem_erase] at hn
      have hn2 := (mem_zset ch r hch n).1 hn.2
      cases hn2 with
      | refl => exact absurd rfl hn.1
      | step hu hnn =>
        rename_i u
        apply Finset.mem_image.2
        exact ⟨⟨u, n⟩, Finset.mem_sigma.2 ⟨(mem_zset ch r hch u).2 hu, hnn⟩, rfl⟩
    calc (Z.erase r).card ≤ ((Z.sigma (fun u => ch u)).image (fun p => p.2)).card :=
          Finset.card_le_card this
      _ ≤ _ := Finset.card_image_le
  rw [Finset.card_sigma] at h1
  have := Finset.card_erase_add_one hr
  omega


noncomputable def chD (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (w : ℕ) : Finset ℕ :=
  if n ≤ w ∧ w < n + C.size then
    match (gateAt C (w - n)).op with
    | GateOp.and => if v = true then (gateAt C (w - n)).inputs.toFinset
        else ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v))).toFinset
    | GateOp.or => if v = false then (gateAt C (w - n)).inputs.toFinset
        else ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v))).toFinset
    | _ => ∅
  else ∅

lemma chD_out (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (w : ℕ)
    (h : ¬ (n ≤ w ∧ w < n + C.size)) : chD C z n v w = ∅ := by
  simp [chD, h]

lemma chD_mem (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (w k : ℕ)
    (h : k ∈ chD C z n v w) :
    (n ≤ w ∧ w < n + C.size) ∧ k ∈ (gateAt C (w - n)).inputs := by
  by_cases hw : n ≤ w ∧ w < n + C.size
  · refine ⟨hw, ?_⟩
    unfold chD at h
    rw [if_pos hw] at h
    generalize (gateAt C (w - n)).op = op at h
    cases op <;> simp at h
    · split_ifs at h
      · simpa using h
      · have := (Option.mem_toFinset.1 h)
        exact List.mem_of_find?_eq_some this
    · split_ifs at h
      · simpa using h
      · have := (Option.mem_toFinset.1 h)
        exact List.mem_of_find?_eq_some this
  · rw [chD_out C z n v w hw] at h; simp at h

lemma chD_lt (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (hr : ReadsBack n C)
    (w k : ℕ) (h : k ∈ chD C z n v w) : k < w := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := chD_mem C z n v w k h
  have := hr (w - n) (by simpa [Circuit.size] using (by omega : w - n < C.size)) k h3
  omega

lemma chD_cases (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (hf : FanInTwo C) (w : ℕ)
    (hw : n ≤ w ∧ w < n + C.size) :
    ((gateAt C (w - n)).op = GateOp.and ∧ v = true ∧
        chD C z n v w = (gateAt C (w - n)).inputs.toFinset) ∨
    ((gateAt C (w - n)).op = GateOp.or ∧ v = false ∧
        chD C z n v w = (gateAt C (w - n)).inputs.toFinset) ∨
    ((gateAt C (w - n)).op = GateOp.and ∧ v = false ∧
        chD C z n v w = ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v))).toFinset) ∨
    ((gateAt C (w - n)).op = GateOp.or ∧ v = true ∧
        chD C z n v w = ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v))).toFinset) ∨
    ((gateAt C (w - n)).op = GateOp.not ∧ chD C z n v w = ∅) := by
  have hg : gateAt C (w - n) ∈ C.gates := by
    have hlt : w - n < C.gates.length := by simpa [Circuit.size] using (by omega : w - n < C.size)
    have : gateAt C (w - n) = C.gates[w - n] := List.getD_eq_getElem _ _ hlt
    rw [this]; exact List.getElem_mem hlt
  have hop := (hf _ hg).1
  have hop' : (gateAt C (w - n)).op = GateOp.and ∨ (gateAt C (w - n)).op = GateOp.or ∨
      (gateAt C (w - n)).op = GateOp.not := by simpa using hop
  unfold chD
  rw [if_pos hw]
  rcases hop' with h | h | h <;> rw [h] <;> cases v <;> simp [h]

lemma chD_val (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (hf : FanInTwo C)
    (hr : ReadsBack n C) (hz : z.length = n) (w k : ℕ) (h : k ∈ chD C z n v w)
    (hv : val C z w = v) : val C z k = v := by
  obtain ⟨hw, hk⟩ := chD_mem C z n v w k h
  have hj : w - n < C.size := by omega
  have hg := val_gate C z n hz hr (w - n) hj
  have hw' : n + (w - n) = w := by omega
  rw [hw'] at hg
  rw [hg] at hv
  rcases chD_cases C z n v hf w hw with ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hc⟩
  · subst hvv; rw [ho] at hv
    simp [GateOp.eval, List.all_eq_true] at hv
    exact hv k hk
  · subst hvv; rw [ho] at hv
    simp [GateOp.eval] at hv
    exact hv k hk
  · rw [hc] at h
    have := List.find?_some (Option.mem_toFinset.1 h)
    simpa using this
  · rw [hc] at h
    have := List.find?_some (Option.mem_toFinset.1 h)
    simpa using this
  · rw [hc] at h; simp at h

lemma length_filter_eq_sum (l : List Gate) (P : Gate → Bool) :
    (l.filter P).length =
      ∑ j ∈ Finset.range l.length, if P (l.getD j ⟨GateOp.or, []⟩) = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.length_cons, Finset.sum_range_succ' _ l.length]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [List.filter_cons]
    by_cases hp : P g = true
    · simp [hp, ih]
    · simp [hp, ih]

def br2 (C : Circuit) (n : ℕ) (v : Bool) (w : ℕ) : Prop :=
  n ≤ w ∧ w < n + C.size ∧ (gateAt C (w - n)).op = (if v = true then GateOp.and else GateOp.or) ∧
    (gateAt C (w - n)).inputs.length = 2

open Classical in
lemma chD_card (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (hf : FanInTwo C) (w : ℕ) :
    (chD C z n v w).card + (if w < n then 1 else 0) ≤ 1 + (if br2 C n v w then 1 else 0) := by
  by_cases hw : n ≤ w ∧ w < n + C.size
  · have hlen : (gateAt C (w - n)).inputs.length ≤ 2 := by
      have hlt : w - n < C.gates.length := by simpa [Circuit.size] using (by omega : w - n < C.size)
      have hg : gateAt C (w - n) ∈ C.gates := by
        have : gateAt C (w - n) = C.gates[w - n] := List.getD_eq_getElem _ _ hlt
        rw [this]; exact List.getElem_mem hlt
      exact (hf _ hg).2
    have hnl : ¬ w < n := by omega
    rcases chD_cases C z n v hf w hw with ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hc⟩
    · rw [hc]; simp only [hnl, if_false]
      have h1 : (gateAt C (w - n)).inputs.toFinset.card ≤ (gateAt C (w - n)).inputs.length :=
        List.toFinset_card_le _
      by_cases h2 : (gateAt C (w - n)).inputs.length = 2
      · have : br2 C n v w := ⟨hw.1, hw.2, by simp [ho, hvv], h2⟩
        simp [this]; omega
      · have : ¬ br2 C n v w := fun h => h2 h.2.2.2
        simp [this]; omega
    · rw [hc]; simp only [hnl, if_false]
      have h1 : (gateAt C (w - n)).inputs.toFinset.card ≤ (gateAt C (w - n)).inputs.length :=
        List.toFinset_card_le _
      by_cases h2 : (gateAt C (w - n)).inputs.length = 2
      · have : br2 C n v w := ⟨hw.1, hw.2, by simp [ho, hvv], h2⟩
        simp [this]; omega
      · have : ¬ br2 C n v w := fun h => h2 h.2.2.2
        simp [this]; omega
    · rw [hc]; simp only [hnl, if_false]
      have : ¬ br2 C n v w := by
        intro h; have := h.2.2.1; simp [ho, hvv] at this
      have h3 : ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v))).toFinset.card ≤ 1 := by
        cases (gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v)) <;> simp
      simp [this]; omega
    · rw [hc]; simp only [hnl, if_false]
      have : ¬ br2 C n v w := by
        intro h; have := h.2.2.1; simp [ho, hvv] at this
      have h3 : ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v))).toFinset.card ≤ 1 := by
        cases (gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = v)) <;> simp
      simp [this]; omega
    · rw [hc]; simp [hnl]
  · rw [chD_out C z n v w hw]
    have : ¬ br2 C n v w := fun h => hw ⟨h.1, h.2.1⟩
    by_cases h : w < n <;> simp [h, this]

lemma reach_val (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (hf : FanInTwo C)
    (hr : ReadsBack n C) (hz : z.length = n) (r : ℕ) (hv : val C z r = v) {w : ℕ}
    (h : Reach (chD C z n v) r w) : val C z w = v := by
  induction h with
  | refl => exact hv
  | step hu hn ih => exact chD_val C z n v hf hr hz _ _ hn ih

lemma transfer (C : Circuit) (z z' : List Bool) (n : ℕ) (v : Bool) (hf : FanInTwo C)
    (hr : ReadsBack n C) (hz : z.length = n) (hz' : z'.length = n)
    (r : ℕ) (hrlt : r < n + C.size) (hv : val C z r = v)
    (hin : ∀ w, Reach (chD C z n v) r w → w < n → val C z' w = val C z w)
    (hnot : ∀ w, Reach (chD C z n v) r w → n ≤ w → w < n + C.size →
      (gateAt C (w - n)).op = GateOp.not → val C z' w = val C z w) :
    val C z' r = v := by
  have hch := chD_lt C z n v hr
  have key : ∀ w, Reach (chD C z n v) r w → val C z' w = v := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      have hzv := reach_val C z n v hf hr hz r hv hw
      by_cases hwn : w < n
      · rw [hin w hw hwn, hzv]
      · have hwr := reach_le (chD C z n v) r hch hw
        have hrange : n ≤ w ∧ w < n + C.size := ⟨by omega, by omega⟩
        have hj : w - n < C.size := by omega
        have hw' : n + (w - n) = w := by omega
        have g1 := val_gate C z n hz hr (w - n) hj
        have g2 := val_gate C z' n hz' hr (w - n) hj
        rw [hw'] at g1 g2
        have child : ∀ k, k ∈ chD C z n v w → val C z' k = v := fun k hk =>
          ih k (hch w k hk) (Reach.step hw hk)
        rcases chD_cases C z n v hf w hrange with ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hvv, hc⟩ | ⟨ho, hc⟩
        · subst hvv
          rw [g2, ho]
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
          rintro _ ⟨i, hi, rfl⟩
          exact child i (by rw [hc]; simpa using hi)
        · subst hvv
          rw [g2, ho]
          simp only [GateOp.eval]
          by_contra hne
          have hne' : (List.map (val C z') (gateAt C (w - n)).inputs).any id = true := by simpa using hne
          simp only [List.any_eq_true, List.mem_map, id] at hne'
          obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hne'
          have := child i (by rw [hc]; simpa using hi)
          rw [this] at hx; simp at hx
        · subst hvv
          rw [g1, ho] at hzv
          simp only [GateOp.eval] at hzv
          have hex : ∃ i ∈ (gateAt C (w - n)).inputs, val C z i = false := by
            by_contra hno
            have hno' : ∀ i ∈ (gateAt C (w - n)).inputs, val C z i = true := fun i hi => by
              cases h : val C z i
              · exact absurd ⟨i, hi, h⟩ hno
              · rfl
            have : ((List.map (val C z) (gateAt C (w - n)).inputs).all id) = true := by
              simp only [List.all_eq_true, List.mem_map, id]
              rintro _ ⟨i, hi, rfl⟩
              exact hno' i hi
            rw [this] at hzv; simp at hzv
          have hsome : ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = false))).isSome := by
            rw [List.find?_isSome]
            obtain ⟨i, hi, h⟩ := hex
            exact ⟨i, hi, by simpa using h⟩
          obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hsome
          have hcm : c ∈ chD C z n false w := by rw [hc, hc']; simp
          have hcin := List.mem_of_find?_eq_some hc'
          have hcz := child c hcm
          rw [g2, ho]
          simp only [GateOp.eval]
          have : ¬ ((List.map (val C z') (gateAt C (w - n)).inputs).all id = true) := by
            intro hall
            simp only [List.all_eq_true, List.mem_map, id] at hall
            have := hall _ ⟨c, hcin, rfl⟩
            rw [hcz] at this; simp at this
          simpa using this
        · subst hvv
          rw [g1, ho] at hzv
          simp only [GateOp.eval] at hzv
          have hex : ∃ i ∈ (gateAt C (w - n)).inputs, val C z i = true := by
            have := hzv
            simp only [List.any_eq_true, List.mem_map, id] at this
            obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := this
            exact ⟨i, hi, hx⟩
          have hsome : ((gateAt C (w - n)).inputs.find? (fun i => decide (val C z i = true))).isSome := by
            rw [List.find?_isSome]
            obtain ⟨i, hi, h⟩ := hex
            exact ⟨i, hi, by simpa using h⟩
          obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hsome
          have hcm : c ∈ chD C z n true w := by rw [hc, hc']; simp
          have hcin := List.mem_of_find?_eq_some hc'
          have hcz := child c hcm
          rw [g2, ho]
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
          exact ⟨_, ⟨c, hcin, rfl⟩, hcz⟩
        · exact (hnot w hw hrange.1 hrange.2 ho).trans hzv
  exact key r Reach.refl

open Classical in
lemma leaves_bound (C : Circuit) (z : List Bool) (n : ℕ) (v : Bool) (hf : FanInTwo C)
    (hr : ReadsBack n C) (r : ℕ) :
    ((zset (chD C z n v) r).filter (fun u => u < n)).card ≤
      1 + ((zset (chD C z n v) r).filter (fun u => br2 C n v u)).card := by
  have hch := chD_lt C z n v hr
  have h1 := card_zset (chD C z n v) r hch
  generalize zset (chD C z n v) r = Z at h1 ⊢
  have h2 : ∑ u ∈ Z, ((chD C z n v u).card + (if u < n then 1 else 0)) ≤
      ∑ u ∈ Z, (1 + (if br2 C n v u then 1 else 0)) :=
    Finset.sum_le_sum (fun u _ => chD_card C z n v hf u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  have e1 : ∑ u ∈ Z, (if u < n then 1 else 0) = (Z.filter (fun u => u < n)).card := by
    rw [Finset.sum_boole]; simp
  have e2 : ∑ u ∈ Z, (if br2 C n v u then 1 else 0) = (Z.filter (fun u => br2 C n v u)).card := by
    rw [Finset.sum_boole]; simp
  have e3 : ∑ u ∈ Z, (1 : ℕ) = Z.card := by simp
  rw [e1, e2, e3] at h2
  omega

lemma gateAt_mem (C : Circuit) (j : ℕ) (hj : j < C.size) : gateAt C j ∈ C.gates := by
  have hlt : j < C.gates.length := by simpa [Circuit.size] using hj
  have : gateAt C j = C.gates[j] := List.getD_eq_getElem _ _ hlt
  rw [this]; exact List.getElem_mem hlt

lemma ops_cases (C : Circuit) (hf : FanInTwo C) (j : ℕ) (hj : j < C.size) :
    (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or ∨ (gateAt C j).op = GateOp.not := by
  have := (hf _ (gateAt_mem C j hj)).1
  simpa using this

lemma notCount_eq (C : Circuit) : PEqualNP.NotBracket.notCount C =
    ∑ j ∈ Finset.range C.size, if (gateAt C j).op = GateOp.not then 1 else 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [length_filter_eq_sum]
  simp [Circuit.size, gateAt]

lemma not_unique (C : Circuit) (hc : PEqualNP.NotBracket.notCount C ≤ 1) (j k : ℕ) (hj : j < C.size) (hk : k < C.size)
    (oj : (gateAt C j).op = GateOp.not) (ok : (gateAt C k).op = GateOp.not) : j = k := by
  by_contra hne
  rw [notCount_eq] at hc
  have hsub : ({j, k} : Finset ℕ) ⊆ Finset.range C.size := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [*]
  have := Finset.sum_le_sum_of_subset (f := fun j => if (gateAt C j).op = GateOp.not then 1 else 0) hsub
  rw [Finset.sum_pair hne] at this
  have h2 : (if (gateAt C j).op = GateOp.not then 1 else 0) +
      (if (gateAt C k).op = GateOp.not then 1 else 0) = 2 := by
    rw [if_pos oj, if_pos ok]
  omega

lemma val_mono (C : Circuit) (n : ℕ) (hr : ReadsBack n C) (z z' : List Bool)
    (hz : z.length = n) (hz' : z'.length = n)
    (hle : ∀ i, z.getD i false = true → z'.getD i false = true) (k : ℕ) (hkC : k ≤ C.size)
    (hk : ∀ j < k, (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) :
    ∀ w, w < n + k → val C z w = true → val C z' w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwn : w < n
    · rw [val_input C z w (by omega)] at hv
      rw [val_input C z' w (by omega)]
      exact hle w hv
    · have hj : w - n < C.size := by omega
      have hw' : n + (w - n) = w := by omega
      have g1 := val_gate C z n hz hr (w - n) hj
      have g2 := val_gate C z' n hz' hr (w - n) hj
      rw [hw'] at g1 g2
      rw [g1] at hv
      rw [g2]
      have hin : ∀ i ∈ (gateAt C (w - n)).inputs, i < w := fun i hi => by
        have := hr (w - n) (by simpa [Circuit.size] using hj) i hi
        omega
      rcases hk (w - n) (by omega) with ho | ho
      · rw [ho] at hv ⊢
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id] at hv ⊢
        rintro _ ⟨i, hi, rfl⟩
        exact ih i (hin i hi) (by have := hin i hi; omega) (hv _ ⟨i, hi, rfl⟩)
      · rw [ho] at hv ⊢
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id] at hv ⊢
        obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hv
        exact ⟨_, ⟨i, hi, rfl⟩, ih i (hin i hi) (by have := hin i hi; omega) hx⟩

lemma not_stable_true (C : Circuit) (n : ℕ) (hf : FanInTwo C) (hr : ReadsBack n C)
    (hc : PEqualNP.NotBracket.notCount C ≤ 1) (z z' : List Bool) (hz : z.length = n) (hz' : z'.length = n)
    (hle : ∀ i, z'.getD i false = true → z.getD i false = true) (j : ℕ) (hj : j < C.size)
    (ho : (gateAt C j).op = GateOp.not) (hv : val C z (n + j) = true) :
    val C z' (n + j) = true := by
  have hpre : ∀ j' < j, (gateAt C j').op = GateOp.and ∨ (gateAt C j').op = GateOp.or := by
    intro j' hj'
    rcases ops_cases C hf j' (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have := not_unique C hc j' j (by omega) hj h ho; omega
  have g1 := val_gate C z n hz hr j hj
  have g2 := val_gate C z' n hz' hr j hj
  rw [g1, ho] at hv
  rw [g2, ho]
  revert hv
  cases hin : (gateAt C j).inputs with
  | nil => simp [GateOp.eval]
  | cons i0 rest =>
    have hi0 : i0 < n + j := hr j (by simpa [Circuit.size] using hj) i0 (by rw [hin]; simp)
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    intro h
    have h0 : val C z i0 = false := by simpa using h
    cases h' : val C z' i0
    · simp
    · exfalso
      have := val_mono C n hr z' z hz' hz hle j (by omega) hpre i0 hi0 h'
      rw [h0] at this; simp at this

lemma not_stable_false (C : Circuit) (n : ℕ) (hf : FanInTwo C) (hr : ReadsBack n C)
    (hc : PEqualNP.NotBracket.notCount C ≤ 1) (z z' : List Bool) (hz : z.length = n) (hz' : z'.length = n)
    (hle : ∀ i, z.getD i false = true → z'.getD i false = true) (j : ℕ) (hj : j < C.size)
    (ho : (gateAt C j).op = GateOp.not) (hv : val C z (n + j) = false) :
    val C z' (n + j) = false := by
  have hpre : ∀ j' < j, (gateAt C j').op = GateOp.and ∨ (gateAt C j').op = GateOp.or := by
    intro j' hj'
    rcases ops_cases C hf j' (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have := not_unique C hc j' j (by omega) hj h ho; omega
  have g1 := val_gate C z n hz hr j hj
  have g2 := val_gate C z' n hz' hr j hj
  rw [g1, ho] at hv
  rw [g2, ho]
  revert hv
  cases hin : (gateAt C j).inputs with
  | nil => simp [GateOp.eval]
  | cons i0 rest =>
    have hi0 : i0 < n + j := hr j (by simpa [Circuit.size] using hj) i0 (by rw [hin]; simp)
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    intro h
    have h0 : val C z i0 = true := by simpa using h
    have := val_mono C n hr z z' hz hz' hle j (by omega) hpre i0 hi0 h0
    rw [this]; simp

open Classical in
lemma branch_le (C : Circuit) (n : ℕ) (v : Bool) (r : ℕ) (z : List Bool) :
    ((zset (chD C z n v) r).filter (fun u => br2 C n v u)).card ≤
      (C.gates.filter (fun g => decide (g.op = (if v = true then GateOp.and else GateOp.or)) &&
        decide (g.inputs.length = 2))).length := by
  rw [length_filter_eq_sum]
  have : ∑ j ∈ Finset.range C.gates.length,
      (if (decide ((C.gates.getD j ⟨GateOp.or, []⟩).op = (if v = true then GateOp.and else GateOp.or)) &&
        decide ((C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2)) = true then 1 else 0) =
      ((Finset.range C.size).filter (fun j => (gateAt C j).op = (if v = true then GateOp.and else GateOp.or) ∧
        (gateAt C j).inputs.length = 2)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    simp [gateAt, Circuit.size]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun u => u - n)
  · intro u hu
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu
    obtain ⟨_, hb⟩ := hu
    obtain ⟨h1, h2, h3, h4⟩ := hb
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨by omega, h3, h4⟩
  · intro u hu u' hu' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hu'
    have := hu.2.1; have := hu'.2.1
    simp only at h
    omega

def inp {m : ℕ} (x y : Fin m → Bool) : List Bool := List.ofFn x ++ List.ofFn y ++ [false, true]

lemma inp_length {m : ℕ} (x y : Fin m → Bool) : (inp x y).length = 2 * m + 2 := by
  simp [inp]; omega

lemma inp_getD {m : ℕ} (x y : Fin m → Bool) (w : ℕ) :
    (inp x y).getD w false =
      (if h : w < m then x ⟨w, h⟩ else if h2 : w < 2 * m then y ⟨w - m, by omega⟩
        else decide (w = 2 * m + 1)) := by
  simp only [inp, List.getD_eq_getElem?_getD]
  by_cases h1 : w < m
  · have : (List.ofFn x ++ List.ofFn y ++ [false, true])[w]? = some (x ⟨w, h1⟩) := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_ofFn, h1]
    rw [this]; simp [h1]
  · by_cases h2 : w < 2 * m
    · have : (List.ofFn x ++ List.ofFn y ++ [false, true])[w]? = some (y ⟨w - m, by omega⟩) := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp [List.getElem?_ofFn]
        omega
      rw [this]; simp [h1, h2]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn]
      have e : w - (m + m) = w - 2 * m := by omega
      rw [e]
      simp only [h1, h2, dite_false]
      by_cases h3 : w = 2 * m
      · subst h3; simp
      · by_cases h4 : w = 2 * m + 1
        · subst h4; simp
        · have : w - 2 * m ≥ 2 := by omega
          have h5 : ([false, true] : List Bool)[w - 2 * m]? = none := by
            simp; omega
          simp [h5, h4]

lemma L1 (m w : ℕ) : (inp (fun _ : Fin m => true) (fun _ : Fin m => true)).getD w false =
    (decide (w < 2 * m) || decide (w = 2 * m + 1)) := by
  rw [inp_getD]
  by_cases h1 : w < m <;> by_cases h2 : w < 2 * m <;> simp [h1, h2] <;> omega

lemma L2 (m b w : ℕ) :
    (inp (fun i : Fin m => !decide (i.val = b)) (fun i : Fin m => !decide (m + i.val = b))).getD w false =
    ((decide (w < 2 * m) && !decide (w = b)) || decide (w = 2 * m + 1)) := by
  rw [inp_getD]
  by_cases h1 : w < m
  · simp [h1, show w < 2 * m by omega, show w ≠ 2 * m + 1 by omega]
  · by_cases h2 : w < 2 * m
    · have e : m + (w - m) = w := by omega
      simp [h1, h2, e, show w ≠ 2 * m + 1 by omega]
    · simp [h1, h2]

lemma L3 (m w : ℕ) : (inp (fun _ : Fin m => false) (fun _ : Fin m => false)).getD w false =
    decide (w = 2 * m + 1) := by
  rw [inp_getD]
  by_cases h1 : w < m <;> by_cases h2 : w < 2 * m <;> simp [h1, h2] <;> omega

lemma L4 (m i0 w : ℕ) (hi : i0 < m) :
    (inp (fun i : Fin m => decide (i.val = i0)) (fun i : Fin m => decide (i.val = i0))).getD w false =
    ((decide (w < 2 * m) && decide (w = i0 ∨ w = m + i0)) || decide (w = 2 * m + 1)) := by
  rw [inp_getD]
  by_cases h1 : w < m
  · simp [h1, show w < 2 * m by omega, show w ≠ 2 * m + 1 by omega, show w ≠ m + i0 by omega]
  · by_cases h2 : w < 2 * m
    · have e1 : w ≠ i0 := by omega
      have e2 : (w - m = i0) ↔ w = m + i0 := by omega
      simp [h1, h2, e1, e2, show w ≠ 2 * m + 1 by omega]
    · simp [h1, h2]

def zAll (m : ℕ) : List Bool := inp (fun _ : Fin m => true) (fun _ : Fin m => true)
def zFlipA (m b : ℕ) : List Bool :=
  inp (fun i : Fin m => !decide (i.val = b)) (fun i : Fin m => !decide (m + i.val = b))
def zZero (m : ℕ) : List Bool := inp (fun _ : Fin m => false) (fun _ : Fin m => false)
def zFlipO (m i0 : ℕ) : List Bool :=
  inp (fun i : Fin m => decide (i.val = i0)) (fun i : Fin m => decide (i.val = i0))

lemma zAll_len (m : ℕ) : (zAll m).length = 2 * m + 2 := inp_length _ _
lemma zFlipA_len (m b : ℕ) : (zFlipA m b).length = 2 * m + 2 := inp_length _ _
lemma zZero_len (m : ℕ) : (zZero m).length = 2 * m + 2 := inp_length _ _
lemma zFlipO_len (m i0 : ℕ) : (zFlipO m i0).length = 2 * m + 2 := inp_length _ _

open Classical in
lemma tap_and (m : ℕ) (C : Circuit) (hf : FanInTwo C) (hr : ReadsBack (2 * m + 2) C)
    (hc : PEqualNP.NotBracket.notCount C ≤ 1) (p : ℕ) (hp : p < 2 * m + 2 + C.size)
    (hspec : ∀ x y : Fin m → Bool, val C (inp x y) p = decide (∀ i, x i = true ∧ y i = true)) :
    2 * m ≤ 1 + (C.gates.filter (fun g => decide (g.op = (if true = true then GateOp.and else GateOp.or)) &&
        decide (g.inputs.length = 2))).length := by
  have hv : val C (zAll m) p = true := by
    unfold zAll; rw [hspec]; simp
  have hch := chD_lt C (zAll m) (2 * m + 2) true hr
  have hall : ∀ b, b < 2 * m → b ∈ zset (chD C (zAll m) (2 * m + 2) true) p := by
    intro b hb
    by_contra hnot
    have hnR : ¬ Reach (chD C (zAll m) (2 * m + 2) true) p b :=
      fun h => hnot ((mem_zset _ _ hch b).2 h)
    have hle : ∀ i, (zFlipA m b).getD i false = true → (zAll m).getD i false = true := by
      intro i hi
      unfold zFlipA at hi; unfold zAll
      rw [L2] at hi; rw [L1]
      simp at hi ⊢
      omega
    have hres := transfer C (zAll m) (zFlipA m b) (2 * m + 2) true hf hr (zAll_len m)
      (zFlipA_len m b) p hp hv
      (by
        intro w hw hwn
        have hne : w ≠ b := fun h => hnR (h ▸ hw)
        rw [val_input C _ w (by rw [zFlipA_len]; omega), val_input C _ w (by rw [zAll_len]; omega)]
        unfold zFlipA zAll
        rw [L2, L1]
        simp [hne])
      (by
        intro w hw hnw hwlt ho
        have hzv := reach_val C (zAll m) (2 * m + 2) true hf hr (zAll_len m) p hv hw
        have hnd : (2 * m + 2) + (w - (2 * m + 2)) = w := by omega
        have := not_stable_true C (2 * m + 2) hf hr hc (zAll m) (zFlipA m b) (zAll_len m)
          (zFlipA_len m b) hle (w - (2 * m + 2)) (by omega) ho (by rw [hnd]; exact hzv)
        rw [hnd] at this
        rw [this, hzv])
    unfold zFlipA at hres
    rw [hspec] at hres
    simp at hres
    by_cases hbm : b < m
    · have := (hres ⟨b, hbm⟩).1
      simp at this
    · have := (hres ⟨b - m, by omega⟩).2
      have e : m + (b - m) = b := by omega
      simp [e] at this
  have hsub : Finset.range (2 * m) ⊆
      (zset (chD C (zAll m) (2 * m + 2) true) p).filter (fun u => u < 2 * m + 2) := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [Finset.mem_filter]
    exact ⟨hall b hb, by omega⟩
  have c1 := Finset.card_le_card hsub
  rw [Finset.card_range] at c1
  have c2 := leaves_bound C (zAll m) (2 * m + 2) true hf hr p
  have c3 := branch_le C (2 * m + 2) true p (zAll m)
  omega

open Classical in
lemma tap_or (m : ℕ) (C : Circuit) (hf : FanInTwo C) (hr : ReadsBack (2 * m + 2) C)
    (hc : PEqualNP.NotBracket.notCount C ≤ 1) (q : ℕ) (hq : q < 2 * m + 2 + C.size)
    (hspec : ∀ x y : Fin m → Bool, val C (inp x y) q = decide (∃ i, x i = true ∧ y i = true)) :
    m ≤ 1 + (C.gates.filter (fun g => decide (g.op = (if false = true then GateOp.and else GateOp.or)) &&
        decide (g.inputs.length = 2))).length := by
  have hv : val C (zZero m) q = false := by
    unfold zZero; rw [hspec]; simp
  have hch := chD_lt C (zZero m) (2 * m + 2) false hr
  have hall : ∀ i0, i0 < m → (i0 ∈ zset (chD C (zZero m) (2 * m + 2) false) q ∨
      m + i0 ∈ zset (chD C (zZero m) (2 * m + 2) false) q) := by
    intro i0 hi0
    by_contra hnot
    push_neg at hnot
    have hn1 : ¬ Reach (chD C (zZero m) (2 * m + 2) false) q i0 :=
      fun h => hnot.1 ((mem_zset _ _ hch i0).2 h)
    have hn2 : ¬ Reach (chD C (zZero m) (2 * m + 2) false) q (m + i0) :=
      fun h => hnot.2 ((mem_zset _ _ hch (m + i0)).2 h)
    have hle : ∀ i, (zZero m).getD i false = true → (zFlipO m i0).getD i false = true := by
      intro i hi
      unfold zZero at hi; unfold zFlipO
      rw [L3] at hi; rw [L4 m i0 i hi0]
      have : i = 2 * m + 1 := by simpa using hi
      subst this; simp
    have hres := transfer C (zZero m) (zFlipO m i0) (2 * m + 2) false hf hr (zZero_len m)
      (zFlipO_len m i0) q hq hv
      (by
        intro w hw hwn
        have hne1 : w ≠ i0 := fun h => hn1 (h ▸ hw)
        have hne2 : w ≠ m + i0 := fun h => hn2 (h ▸ hw)
        rw [val_input C _ w (by rw [zFlipO_len]; omega), val_input C _ w (by rw [zZero_len]; omega)]
        unfold zFlipO zZero
        rw [L4 m i0 w hi0, L3]
        simp [hne1, hne2])
      (by
        intro w hw hnw hwlt ho
        have hzv := reach_val C (zZero m) (2 * m + 2) false hf hr (zZero_len m) q hv hw
        have hnd : (2 * m + 2) + (w - (2 * m + 2)) = w := by omega
        have := not_stable_false C (2 * m + 2) hf hr hc (zZero m) (zFlipO m i0) (zZero_len m)
          (zFlipO_len m i0) hle (w - (2 * m + 2)) (by omega) ho (by rw [hnd]; exact hzv)
        rw [hnd] at this
        rw [this, hzv])
    unfold zFlipO at hres
    rw [hspec] at hres
    simp at hres
    exact hres ⟨i0, hi0⟩ rfl
  have c1 : m ≤ ((zset (chD C (zZero m) (2 * m + 2) false) q).filter (fun u => u < 2 * m + 2)).card := by
    generalize zset (chD C (zZero m) (2 * m + 2) false) q = Z at hall ⊢
    have := Finset.card_le_card_of_injOn (s := Finset.range m)
      (t := Z.filter (fun u => u < 2 * m + 2)) (fun i => if i ∈ Z then i else m + i)
      (by
        intro i hi
        rw [Finset.coe_range, Set.mem_Iio] at hi
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        by_cases h : i ∈ Z
        · rw [if_pos h]; exact ⟨h, by omega⟩
        · rw [if_neg h]
          rcases hall i hi with h' | h'
          · exact absurd h' h
          · exact ⟨h', by omega⟩)
      (by
        intro i hi j hj hij
        rw [Finset.coe_range, Set.mem_Iio] at hi hj
        simp only at hij
        split_ifs at hij <;> omega)
    simpa using this
  have c2 := leaves_bound C (zZero m) (2 * m + 2) false hf hr q
  have c3 := branch_le C (2 * m + 2) false q (zZero m)
  omega

def gtate (m j : ℕ) : Gate :=
  if j < m then ⟨GateOp.and, [j, m + j]⟩
  else if j < 2 * m - 1 then
    ⟨GateOp.or, [if j = m then 2 * m + 2 else 2 * m + 2 + j - 1, 2 * m + 2 + (j - m + 1)]⟩
  else ⟨GateOp.and, [if j = 2 * m - 1 then 2 * m + 2 else 2 * m + 2 + j - 1,
    2 * m + 2 + (j - (2 * m - 1) + 1)]⟩

def consC (m : ℕ) : Circuit := ⟨(List.range (3 * m - 2)).map (gtate m), 2 * m + 2 + (2 * m - 2)⟩

lemma consC_size (m : ℕ) : (consC m).size = 3 * m - 2 := by
  simp [consC, Circuit.size]

lemma consC_gateAt (m j : ℕ) (hj : j < 3 * m - 2) : gateAt (consC m) j = gtate m j := by
  have hlt : j < (consC m).gates.length := by simpa [consC] using hj
  unfold gateAt
  rw [List.getD_eq_getElem _ _ hlt]
  simp [consC]

lemma consC_fan (m : ℕ) : FanInTwo (consC m) := by
  intro g hg
  simp only [consC, List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  unfold gtate
  split_ifs <;> simp

lemma consC_reads (m : ℕ) (hm : 2 ≤ m) : ReadsBack (2 * m + 2) (consC m) := by
  intro j hj i hi
  have hj' : j < 3 * m - 2 := by simpa [consC] using hj
  rw [consC_gateAt m j hj'] at hi
  unfold gtate at hi
  split_ifs at hi <;> simp at hi <;> omega

lemma consC_not (m : ℕ) : PEqualNP.NotBracket.notCount (consC m) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  simp only [consC, List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  unfold gtate
  split_ifs <;> simp

def Tn {m : ℕ} (x y : Fin m → Bool) (i : ℕ) : Bool :=
  if h : i < m then (x ⟨i, h⟩ && y ⟨i, h⟩) else false

lemma consC_val (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) (j : ℕ) (hj : j < 3 * m - 2) :
    val (consC m) (inp x y) (2 * m + 2 + j) =
      (gtate m j).op.eval ((gtate m j).inputs.map (val (consC m) (inp x y))) := by
  have := val_gate (consC m) (inp x y) (2 * m + 2) (inp_length x y) (consC_reads m hm) j
    (by rw [consC_size]; exact hj)
  rw [consC_gateAt m j hj] at this
  exact this

lemma val_t (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) (j : ℕ) (hj : j < m) :
    val (consC m) (inp x y) (2 * m + 2 + j) = Tn x y j := by
  have h := consC_val m hm x y j (by omega)
  have e1 : val (consC m) (inp x y) j = x ⟨j, hj⟩ := by
    rw [val_input _ _ _ (by rw [inp_length]; omega), inp_getD]
    simp [hj]
  have e2 : val (consC m) (inp x y) (m + j) = y ⟨j, hj⟩ := by
    rw [val_input _ _ _ (by rw [inp_length]; omega), inp_getD]
    have : ¬ (m + j < m) := by omega
    have h2 : m + j < 2 * m := by omega
    have h3 : m + j - m = j := by omega
    simp [this, h2, h3]
  rw [h]
  simp only [gtate, if_pos hj, List.map_cons, List.map_nil, GateOp.eval, e1, e2, List.all_cons,
    List.all_nil, id, Bool.and_true, Tn, dif_pos hj]

lemma ex_le_succ (P : ℕ → Prop) (k : ℕ) :
    (∃ i, i ≤ k + 1 ∧ P i) ↔ (∃ i, i ≤ k ∧ P i) ∨ P (k + 1) := by
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases h' : i = k + 1
    · subst h'; exact Or.inr h
    · exact Or.inl ⟨i, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨k + 1, le_refl _, h⟩

lemma all_le_succ (P : ℕ → Prop) (k : ℕ) :
    (∀ i, i ≤ k + 1 → P i) ↔ (∀ i, i ≤ k → P i) ∧ P (k + 1) := by
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h (k + 1) (le_refl _)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases h' : i = k + 1
    · subst h'; exact h2
    · exact h1 i (by omega)

def wOr (m k : ℕ) : ℕ := if k = 0 then 2 * m + 2 else 2 * m + 2 + (m + k - 1)
def wAnd (m k : ℕ) : ℕ := if k = 0 then 2 * m + 2 else 2 * m + 2 + (2 * m - 2 + k)

lemma val_or (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) :
    ∀ k, k < m → (val (consC m) (inp x y) (wOr m k) = true ↔ ∃ i, i ≤ k ∧ Tn x y i = true) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have := val_t m hm x y 0 hk
    simp only [wOr, if_true, Nat.add_zero] at this ⊢
    rw [this]
    constructor
    · intro h; exact ⟨0, le_refl _, h⟩
    · rintro ⟨i, hi, h⟩
      have : i = 0 := by omega
      subst this; exact h
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hj : m + k < 3 * m - 2 := by omega
    have h := consC_val m hm x y (m + k) hj
    have hlt1 : ¬ (m + k < m) := by omega
    have hlt2 : m + k < 2 * m - 1 := by omega
    have e1 : val (consC m) (inp x y) (if m + k = m then 2 * m + 2 else 2 * m + 2 + (m + k) - 1) =
        val (consC m) (inp x y) (wOr m k) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [wOr]
      · have : m + k ≠ m := by omega
        simp only [this, if_false, wOr, hk0]
        congr 1
        omega
    have e2 : val (consC m) (inp x y) (2 * m + 2 + (m + k - m + 1)) = Tn x y (k + 1) := by
      have : m + k - m + 1 = k + 1 := by omega
      rw [this]; exact val_t m hm x y (k + 1) hk
    have hw : wOr m (k + 1) = 2 * m + 2 + (m + k) := by
      simp [wOr] <;> omega
    rw [hw, h]
    simp only [gtate, if_neg hlt1, if_pos hlt2, List.map_cons, List.map_nil, GateOp.eval, e1, e2,
      List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true]
    rw [ih', ex_le_succ (fun i => Tn x y i = true) k]

lemma val_and (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) :
    ∀ k, k < m → (val (consC m) (inp x y) (wAnd m k) = true ↔ ∀ i, i ≤ k → Tn x y i = true) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have := val_t m hm x y 0 hk
    simp only [wAnd, if_true, Nat.add_zero] at this ⊢
    rw [this]
    constructor
    · intro h i hi
      have : i = 0 := by omega
      subst this; exact h
    · intro h; exact h 0 (le_refl _)
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hj : 2 * m - 1 + k < 3 * m - 2 := by omega
    have h := consC_val m hm x y (2 * m - 1 + k) hj
    have hlt1 : ¬ (2 * m - 1 + k < m) := by omega
    have hlt2 : ¬ (2 * m - 1 + k < 2 * m - 1) := by omega
    have e1 : val (consC m) (inp x y)
        (if 2 * m - 1 + k = 2 * m - 1 then 2 * m + 2 else 2 * m + 2 + (2 * m - 1 + k) - 1) =
        val (consC m) (inp x y) (wAnd m k) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [wAnd]
      · have : 2 * m - 1 + k ≠ 2 * m - 1 := by omega
        simp only [this, if_false, wAnd, hk0]
        congr 1
        omega
    have e2 : val (consC m) (inp x y) (2 * m + 2 + (2 * m - 1 + k - (2 * m - 1) + 1)) =
        Tn x y (k + 1) := by
      have : 2 * m - 1 + k - (2 * m - 1) + 1 = k + 1 := by omega
      rw [this]; exact val_t m hm x y (k + 1) hk
    have hw : wAnd m (k + 1) = 2 * m + 2 + (2 * m - 1 + k) := by
      simp [wAnd] <;> omega
    rw [hw, h]
    simp only [gtate, if_neg hlt1, if_neg hlt2, List.map_cons, List.map_nil, GateOp.eval, e1, e2,
      List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true]
    rw [ih', all_le_succ (fun i => Tn x y i = true) k]

lemma spec_and (m : ℕ) (hm : 1 ≤ m) (x y : Fin m → Bool) :
    (∀ i, i ≤ m - 1 → Tn x y i = true) ↔ ∀ i : Fin m, x i = true ∧ y i = true := by
  constructor
  · intro h i
    have := h i.val (by have := i.isLt; omega)
    simpa [Tn, i.isLt] using this
  · intro h i hi
    have him : i < m := by omega
    simp only [Tn, dif_pos him, Bool.and_eq_true]
    exact h ⟨i, him⟩

lemma spec_or (m : ℕ) (hm : 1 ≤ m) (x y : Fin m → Bool) :
    (∃ i, i ≤ m - 1 ∧ Tn x y i = true) ↔ ∃ i : Fin m, x i = true ∧ y i = true := by
  constructor
  · rintro ⟨i, hi, h⟩
    have him : i < m := by omega
    simp only [Tn, dif_pos him, Bool.and_eq_true] at h
    exact ⟨⟨i, him⟩, h⟩
  · rintro ⟨i, h⟩
    refine ⟨i.val, by have := i.isLt; omega, ?_⟩
    simpa [Tn, i.isLt] using h

lemma pred_and_eq (g : Gate) :
    (decide (g.op = (if true = true then GateOp.and else GateOp.or)) && decide (g.inputs.length = 2)) =
      (GateOp.casesOn (motive := fun _ => Bool) g.op (g.inputs.length == 2) false false
        (fun _ => false) false) := by
  rcases g with ⟨op, ins⟩
  cases op <;> simp [beq_eq_decide]

lemma pred_or_eq (g : Gate) :
    (decide (g.op = (if false = true then GateOp.and else GateOp.or)) && decide (g.inputs.length = 2)) =
      (GateOp.casesOn (motive := fun _ => Bool) g.op false (g.inputs.length == 2) false
        (fun _ => false) false) := by
  rcases g with ⟨op, ins⟩
  cases op <;> simp [beq_eq_decide]

lemma count_split (C : Circuit) :
    (C.gates.filter (fun g => GateOp.casesOn (motive := fun _ => Bool) g.op (g.inputs.length == 2)
      false false (fun _ => false) false)).length +
    (C.gates.filter (fun g => GateOp.casesOn (motive := fun _ => Bool) g.op false
      (g.inputs.length == 2) false (fun _ => false) false)).length +
    PEqualNP.NotBracket.notCount C ≤ C.size := by
  unfold PEqualNP.NotBracket.notCount
  rw [length_filter_eq_sum, length_filter_eq_sum, length_filter_eq_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ j ∈ Finset.range C.gates.length, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        generalize C.gates.getD j ⟨GateOp.or, []⟩ = g
        rcases g with ⟨op, ins⟩
        cases op <;> simp <;> (try split_ifs) <;> omega
    _ = C.size := by simp [Circuit.size]

end PEqualNP.Outside.L_lib_1552

theorem PEqualNP.Outside.L_lib_1552 : (∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.casesOn (motive := fun _ => Bool)
      g.op (g.inputs.length == 2) false false (fun _ => false) false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.casesOn (motive := fun _ => Bool)
      g.op false (g.inputs.length == 2) false (fun _ => false) false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size) := by
  intro m hm
  dsimp only
  refine ⟨⟨PEqualNP.Outside.L_lib_1552.consC m, ?_,
    PEqualNP.Outside.L_lib_1552.consC_not m, PEqualNP.Outside.L_lib_1552.consC_size m⟩, ?_⟩
  · have hp : PEqualNP.Outside.L_lib_1552.wAnd m (m - 1) <
        2 * m + 2 + (PEqualNP.Outside.L_lib_1552.consC m).size := by
      rw [PEqualNP.Outside.L_lib_1552.consC_size]
      unfold PEqualNP.Outside.L_lib_1552.wAnd
      split_ifs <;> omega
    have hq : PEqualNP.Outside.L_lib_1552.wOr m (m - 1) <
        2 * m + 2 + (PEqualNP.Outside.L_lib_1552.consC m).size := by
      rw [PEqualNP.Outside.L_lib_1552.consC_size]
      unfold PEqualNP.Outside.L_lib_1552.wOr
      split_ifs <;> omega
    refine ⟨PEqualNP.Outside.L_lib_1552.consC_fan m,
      PEqualNP.Outside.L_lib_1552.consC_reads m hm, ⟨⟨_, hp⟩, ⟨_, hq⟩, ?_⟩⟩
    intro x y
    constructor
    · show PEqualNP.Outside.L_lib_1552.val (PEqualNP.Outside.L_lib_1552.consC m)
        (PEqualNP.Outside.L_lib_1552.inp x y) _ = _
      rw [Bool.eq_iff_iff, decide_eq_true_eq,
        PEqualNP.Outside.L_lib_1552.val_and m hm x y (m - 1) (by omega)]
      exact PEqualNP.Outside.L_lib_1552.spec_and m (by omega) x y
    · show PEqualNP.Outside.L_lib_1552.val (PEqualNP.Outside.L_lib_1552.consC m)
        (PEqualNP.Outside.L_lib_1552.inp x y) _ = _
      rw [Bool.eq_iff_iff, decide_eq_true_eq,
        PEqualNP.Outside.L_lib_1552.val_or m hm x y (m - 1) (by omega)]
      exact PEqualNP.Outside.L_lib_1552.spec_or m (by omega) x y
  · intro C hreal hnot
    obtain ⟨hf, hr, p, q, hpq⟩ := hreal
    have h1 := PEqualNP.Outside.L_lib_1552.tap_and m C hf hr hnot p.val p.isLt
      (fun x y => (hpq x y).1)
    have h2 := PEqualNP.Outside.L_lib_1552.tap_or m C hf hr hnot q.val q.isLt
      (fun x y => (hpq x y).2)
    rw [List.filter_congr (fun g _ => PEqualNP.Outside.L_lib_1552.pred_and_eq g)] at h1
    rw [List.filter_congr (fun g _ => PEqualNP.Outside.L_lib_1552.pred_or_eq g)] at h2
    have hs := PEqualNP.Outside.L_lib_1552.count_split C
    show 2*m-1 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.casesOn
        (motive := fun _ => Bool) g.op (g.inputs.length == 2) false false (fun _ => false) false)).length ∧
      m-1 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.casesOn
        (motive := fun _ => Bool) g.op false (g.inputs.length == 2) false (fun _ => false) false)).length ∧
      3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size
    refine ⟨by omega, by omega, by omega⟩
