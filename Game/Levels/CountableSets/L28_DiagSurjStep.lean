import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 28
Title "全射性：帰納段階"

Introduction "全射性：帰納段階。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射性：帰納段階。 -/
Statement (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  Hint "現在の番号を持つ組を取り出します。"
  rcases ih with ⟨⟨a, b⟩, h⟩
  Hint "第二成分が0か後続かに分けます。"
  rcases b with _ | b
  Hint "第二成分が0なら次の対角線へ進みます。"
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  Hint "後続なら同じ対角線の次の組を選びます。"
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

NewTheorem TextII.diagNextWithin

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
