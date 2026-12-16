import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 5
Title "演習27.2(1)の具体例：全単射でも加法を保たない"

Introduction "記述式の演習27.2(1)：全単射だけではなく指定された演算や関係の保存（逆方向も）を確認する必要があります。一つの写像の失敗は二対象の非同型を意味しません。"

/-- 演習27.2(1)の具体例：全単射でも加法を保たない。 -/
Statement : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  Hint "加法を保つと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "0と0を代入して反例を作ります。"
  Hint (hidden := true) "入力例：`have h0 := h 0 0`。変数名は画面に合わせてください。"
  have h0 := h 0 0
  Hint "写像の定義を展開して整数の等式にします。"
  Hint (hidden := true) "入力例：`change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0`。変数名は画面に合わせてください。"
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  Hint "1と2の等号は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at h0`。変数名は画面に合わせてください。"
  norm_num at h0

NewDefinition TextII.PreservesAdd
NewTheorem TextII.shiftInverse

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 加法を保つと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 0と0を代入して反例を作ります。 Lean：`have h0 := h 0 0`\n3. 定義上等しい具体的な式に読み替える。 写像の定義を展開して整数の等式にします。 Lean：`change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0`\n4. 具体的な数値を計算する。 1と2の等号は矛盾です。 Lean：`norm_num at h0`"
