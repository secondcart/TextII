import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 1
Title "演習28.1：集合演算と要素追跡"

Introduction "要素追跡で証明しましょう。集合の等号と連言の組み立て方を思い出してください。まず自分で最初の一手を考えてみましょう。"

/-- 演習28.1：集合演算と要素追跡。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  Hint "集合の等号を元の所属条件に帰着します。"
  Hint (hidden := true) "入力例：`ext x`。変数名は画面に合わせてください。"
  ext x
  Hint "二方向を考えます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左側の所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "三つの所属条件に分解します。"
  Hint (hidden := true) "入力例：`rcases hx with ⟨ha, hb, hc⟩`。変数名は画面に合わせてください。"
  rcases hx with ⟨ha, hb, hc⟩
  Hint "連言の組み立て方を変えます。"
  Hint (hidden := true) "入力例：`exact ⟨⟨ha, hb⟩, hc⟩`。変数名は画面に合わせてください。"
  exact ⟨⟨ha, hb⟩, hc⟩
  Hint "右側の所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "三つの条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases hx with ⟨⟨ha, hb⟩, hc⟩`。変数名は画面に合わせてください。"
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  Hint "左側の所属条件を組み立てます。"
  Hint (hidden := true) "入力例：`exact ⟨ha, hb, hc⟩`。変数名は画面に合わせてください。"
  exact ⟨ha, hb, hc⟩


Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 集合の等号を元の所属条件に帰着します。 Lean：`ext x`\n2. 結論を構成する条件を個別に示す。 二方向を考えます。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 左側の所属を仮定します。 Lean：`intro hx`\n4. 仮定を分解し、必要な証人や条件を取り出す。 三つの所属条件に分解します。 Lean：`rcases hx with ⟨ha, hb, hc⟩`\n5. 得られた証明を現在の結論に適用する。 連言の組み立て方を変えます。 Lean：`exact ⟨⟨ha, hb⟩, hc⟩`\n6. 仮定を置くか、任意の対象を固定する。 右側の所属を仮定します。 Lean：`intro hx`\n7. 仮定を分解し、必要な証人や条件を取り出す。 三つの条件を取り出します。 Lean：`rcases hx with ⟨⟨ha, hb⟩, hc⟩`\n8. 得られた証明を現在の結論に適用する。 左側の所属条件を組み立てます。 Lean：`exact ⟨ha, hb, hc⟩`"
