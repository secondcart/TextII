import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 51
Title "閉じた下方集合は切断でない"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

途中で `r ∈ {q | q ≤ r}` が分かると、どの条件に使えるでしょうか。
"

/-- 閉じた下方集合は切断でない。 -/
Statement (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  Hint (strict := true) "切断であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "境目自身が集合に入っています。途中で使う `{r} ∈ \{q | q ≤ {r}}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : {r} ∈ (\{q : ℚ | q ≤ {r}} : Set ℚ) := le_refl {r}`"
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  Hint (strict := true) "境目より大きい元が存在するはずです。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h}.2.2.2 {r} {hr} with ⟨y, hy, hlt⟩`"
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  Hint (strict := true) "両立しない二つの事実を組み合わせると矛盾が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`exact (not_lt_of_ge {hy}) {hlt}`"
  exact (not_lt_of_ge hy) hlt

NewTheorem TextII.cutTwoLarger

Conclusion "
### 紙の証明
r 以下の有理数を集めると r 自身も集合に入る。切断であれば、r より大きく同じ集合に入る元が存在するはずである。しかし所属条件よりその元は r 以下となり、矛盾する。
"
