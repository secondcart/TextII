import Game.Topics.Relations

World "Relations"
Level 16
Title "整数の整除関係：成立"

Introduction "dvdRel a b は、ある整数 k が存在して b = a*k となることです。数学の a ∣ b と同じ意味です。"

/-- 整数の整除関係：成立。表示された命題を証明してください。 -/
Statement : TextII.dvdRel 2 6 := by
  Hint "整除の定義を存在命題に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.dvdRel`。変数名は画面に合わせてください。"
  unfold TextII.dvdRel
  Hint "6 = 2*3 なので証人 3 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨3, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨3, ?_⟩
  Hint "残りの等式を計算で証明します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.dvdRel

Conclusion "整除の証明では商に当たる整数を証人として与えます。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 整除の定義を存在命題に展開します。 Lean：`unfold TextII.dvdRel`\n2. 現在のゴールに対応する証明操作を行う。 6 = 2*3 なので証人 3 を選びます。 Lean：`refine ⟨3, ?_⟩`\n3. 具体的な数値を計算する。 残りの等式を計算で証明します。 Lean：`norm_num`"
