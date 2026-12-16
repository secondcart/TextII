import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 28
Title "全射性：帰納段階"

Introduction "全射性：帰納段階。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射性：帰納段階。 -/
Statement (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  Hint "現在の番号を持つ組を取り出します。"
  Hint (hidden := true) "入力例：`rcases ih with ⟨⟨a, b⟩, h⟩`。変数名は画面に合わせてください。"
  rcases ih with ⟨⟨a, b⟩, h⟩
  Hint "第二成分が0か後続かに分けます。"
  Hint (hidden := true) "入力例：`rcases b with _ | b`。変数名は画面に合わせてください。"
  rcases b with _ | b
  Hint "第二成分が0なら次の対角線へ進みます。"
  Hint (hidden := true) "入力例：`exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩`。変数名は画面に合わせてください。"
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  Hint "後続なら同じ対角線の次の組を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩`。変数名は画面に合わせてください。"
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

NewTheorem TextII.diagNextWithin

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 現在の番号を持つ組を取り出します。 Lean：`rcases ih with ⟨⟨a, b⟩, h⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 第二成分が0か後続かに分けます。 Lean：`rcases b with _ | b`\n3. 得られた証明を現在の結論に適用する。 第二成分が0なら次の対角線へ進みます。 Lean：`exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩`\n4. 得られた証明を現在の結論に適用する。 後続なら同じ対角線の次の組を選びます。 Lean：`exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩`"
