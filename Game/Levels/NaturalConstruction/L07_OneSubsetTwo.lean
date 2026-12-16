import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 7
Title "演習25.1(2)-B：1 は2の部分集合"

Introduction "演習25.1(2)-B：1 は2の部分集合。仮定と証明目標を確認しましょう。"

/-- 演習25.1(2)-B：1 は2の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint "1 の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "1 の元は1の後者にも属します。"
  Hint (hidden := true) "入力例：`exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx`。変数名は画面に合わせてください。"
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

NewTheorem TextII.oneMemTwo

Conclusion "所属は1自身が2の元であること、包含は1の各元が2の元であることです。両者を区別しましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 1 の任意の元を取ります。 Lean：`intro x hx`\n2. 得られた証明を現在の結論に適用する。 1 の元は1の後者にも属します。 Lean：`exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx`"
