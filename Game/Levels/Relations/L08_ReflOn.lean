import Game.Topics.Relations

World "Relations"
Level 8
Title "部分集合上の反射性"

Introduction "RelReflOn A R は A の元だけについて反射性を要求します。型全体での反射性から、任意の部分集合上の反射性が従います。"

/-- 部分集合上の反射性。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  Hint "部分集合上の反射性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelReflOn`。変数名は画面に合わせてください。"
  unfold TextII.RelReflOn
  Hint "A の任意の元 a と所属条件 ha を導入します。"
  Hint (hidden := true) "入力例：`intro a ha`。変数名は画面に合わせてください。"
  intro a ha
  Hint "型全体の反射性を仮定 h で展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelRefl at h`。変数名は画面に合わせてください。"
  unfold TextII.RelRefl at h
  Hint "全称命題 h を a に適用します。"
  Hint (hidden := true) "入力例：`exact h a`。変数名は画面に合わせてください。"
  exact h a

NewDefinition TextII.RelReflOn

Conclusion "反射性を調べる対象の範囲を区別しましょう。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 部分集合上の反射性の定義を展開します。 Lean：`unfold TextII.RelReflOn`\n2. 仮定を置くか、任意の対象を固定する。 A の任意の元 a と所属条件 ha を導入します。 Lean：`intro a ha`\n3. 定義を展開する。 型全体の反射性を仮定 h で展開します。 Lean：`unfold TextII.RelRefl at h`\n4. 得られた証明を現在の結論に適用する。 全称命題 h を a に適用します。 Lean：`exact h a`"
