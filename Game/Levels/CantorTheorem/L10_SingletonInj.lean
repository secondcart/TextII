import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 10
Title "一元集合への写像は単射"

Introduction "一元集合への写像は単射。定義と仮定の意味を確認しながら証明しましょう。"

/-- 一元集合への写像は単射。 -/
Statement {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint (strict := true) "元 a は自身の一元集合に属します。"
  Hint (hidden := true) "入力例：`have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a`。変数名は画面に合わせてください。"
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  Hint "一元集合の等号を所属条件に適用します。"
  Hint (hidden := true) "入力例：`rw [h] at ha`。変数名は画面に合わせてください。"
  rw [h] at ha
  Hint "写像の値を一元集合として明示します。"
  Hint (hidden := true) "入力例：`change a ∈ (\\{b} : Set α) at ha`。変数名は画面に合わせてください。"
  change a ∈ ({b} : Set α) at ha
  Hint "一元集合の所属条件から入力の等号を得ます。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mp ha`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mp ha

NewTheorem TextII.cantorSingletonMem

Conclusion "一元集合への写像は単射を確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を取ります。 Lean：`intro a b h`\n2. 後で利用する中間結果を証明する。 元 a は自身の一元集合に属します。 Lean：`have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a`\n3. 等式または同値を用いて書き換える。 一元集合の等号を所属条件に適用します。 Lean：`rw [h] at ha`\n4. 定義上等しい具体的な式に読み替える。 写像の値を一元集合として明示します。 Lean：`change a ∈ ({b} : Set α) at ha`\n5. 得られた証明を現在の結論に適用する。 一元集合の所属条件から入力の等号を得ます。 Lean：`exact Set.mem_singleton_iff.mp ha`"
