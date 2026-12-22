import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 28
Title "全射性：帰納段階"

Introduction "
番号 k を持つ組が一つ見つかったとします。第26・27問のどちらで次の組を作るかは、その組のどちらの成分で決まりますか。
"

/-- 全射性：帰納段階。 -/
Statement (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  Hint "現在の番号を持つ組を取り出します。"
  Hint (hidden := true) "入力例　`rcases {ih} with ⟨⟨a, b⟩, h⟩`"
  rcases ih with ⟨⟨a, b⟩, h⟩
  Hint "第二成分が0か後続かに分けます。"
  Hint (hidden := true) "入力例　`rcases {b} with _ | {b}`"
  rcases b with _ | b
  Hint "対角線の末尾です。第26問を使って、次の先頭の組を渡せますか。"
  Hint (hidden := true) "入力例　`exact ⟨(0, {a} + 1), TextII.diagNextRow {a} {k} {h}⟩`"
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  Hint "対角線の途中です。第27問の移動規則を使うと、どんな組になりますか。"
  Hint (hidden := true) "入力例　`exact ⟨({a} + 1, {b}), TextII.diagNextWithin {a} {b} {k} {h}⟩`"
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

NewTheorem TextII.diagNextWithin

Conclusion "
### 証明を振り返る
第二成分が 0 なら次の対角線へ、後続の形なら同じ対角線の次の点へ進みます。どちらでも k + 1 を持つ組が存在するので、帰納段階が完成します。
"
