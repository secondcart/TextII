import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 51
Title "閉じた下方集合は切断でない"

Introduction "
第50問のような集合に端点まで加えると、切断の四条件のどれが失われるでしょうか。
"

/-- 閉じた下方集合は切断でない。 -/
Statement (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  Hint "端点を含めた集合が四条件を満たすと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "境界自身の所属を、等号を許す不等式から確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : {r} ∈ (\{q : ℚ | q ≤ {r}} : Set ℚ) := le_refl {r}`"
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  Hint (strict := true) "四番目の条件を境界に適用し、より大きな元と二つの条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h}.2.2.2 {r} {hr} with ⟨y, hy, hlt⟩`"
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  Hint "その元が集合に入るための上限と、境界より大きいという条件は両立しません。"
  Hint (hidden := true) "入力例　`exact (not_lt_of_ge {hy}) {hlt}`"
  exact (not_lt_of_ge hy) hlt

NewTheorem TextII.cutTwoLarger

Conclusion "
### 紙の証明
r 以下の集合には r が属します。切断なら r より大きい元 y を集合内に取れますが、所属条件から y ≤ r です。よってこの集合は切断ではありません。
"
