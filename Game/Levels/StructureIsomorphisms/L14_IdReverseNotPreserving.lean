import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 14
Title "半順序の反例：逆方向は順序を保たない"

Introduction "恒等写像は全単射ですが、比較不能な元がある半順序では逆方向まで保存するとは限りません。"

/-- 半順序の反例：逆方向は順序を保たない。 -/
Statement : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  Hint "逆方向も順序を保つと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "falseからtrueへの関係を作ります。"
  Hint (hidden := true) "入力例：`have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩`。変数名は画面に合わせてください。"
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  Hint (strict := true) "保存の仮定を適用します。"
  Hint (hidden := true) "入力例：`have hbad := h false true hft`。変数名は画面に合わせてください。"
  have hbad := h false true hft
  Hint "等号だけの関係を展開します。"
  Hint (hidden := true) "入力例：`change false = true at hbad`。変数名は画面に合わせてください。"
  change false = true at hbad
  Hint "異なる真理値の等号は不可能です。"
  Hint (hidden := true) "入力例：`cases hbad`。変数名は画面に合わせてください。"
  cases hbad

NewTheorem TextII.idPreservesOrder

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 逆方向も順序を保つと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 falseからtrueへの関係を作ります。 Lean：`have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩`\n3. 後で利用する中間結果を証明する。 保存の仮定を適用します。 Lean：`have hbad := h false true hft`\n4. 定義上等しい具体的な式に読み替える。 等号だけの関係を展開します。 Lean：`change false = true at hbad`\n5. 現在のゴールに対応する証明操作を行う。 異なる真理値の等号は不可能です。 Lean：`cases hbad`"
