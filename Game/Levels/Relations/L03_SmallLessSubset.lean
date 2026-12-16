import Game.Topics.Relations

World "Relations"
Level 3
Title "有限集合上の関係は直積の部分集合"

Introduction "smallSet は自然数 1,2,3 の集合です。smallLess は両成分が smallSet に属し、第一成分が第二成分より小さい順序対の集合です。"

/-- 有限集合上の関係は直積の部分集合。表示された命題を証明してください。 -/
Statement : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  Hint "任意の順序対 p と smallLess への所属 hp を導入します。"
  Hint (hidden := true) "入力例：`intro p hp`。変数名は画面に合わせてください。"
  intro p hp
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "hp を三つの条件に展開します。`change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp`。"
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp
  Hint "直積への所属は二つの所属条件の連言です。"
  Hint (hidden := true) "入力例：`change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet`。変数名は画面に合わせてください。"
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet
  Hint "hp の最初の条件と、残りの連言の最初の条件を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨hp.1, hp.2.1⟩`。変数名は画面に合わせてください。"
  exact ⟨hp.1, hp.2.1⟩

NewDefinition TextII.smallSet TextII.smallLess

Conclusion "集合 A 上の関係が A × A の部分集合であることを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の順序対 p と smallLess への所属 hp を導入します。 Lean：`intro p hp`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp`\n3. 定義上等しい具体的な式に読み替える。 直積への所属は二つの所属条件の連言です。 Lean：`change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet`\n4. 得られた証明を現在の結論に適用する。 hp の最初の条件と、残りの連言の最初の条件を組み合わせます。 Lean：`exact ⟨hp.1, hp.2.1⟩`"
