import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 55
Title "任意演習19.9-D：共通列挙規則の全射性"

Introduction "任意演習19.9-D：共通列挙規則の全射性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-D：共通列挙規則の全射性。 -/
Statement : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  Hint "任意の有理数を取ります。"
  Hint (hidden := true) "入力例：`intro r`。変数名は画面に合わせてください。"
  intro r
  Hint "分母と分子の番号を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  Hint "共通列挙規則を展開します。"
  Hint (hidden := true) "入力例：`change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r`。変数名は画面に合わせてください。"
  change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r
  Hint "整数の番号付けの逆写像によって分子を復元します。"
  Hint (hidden := true) "入力例：`rw [TextII.intEquiv.symm_apply_apply]`。変数名は画面に合わせてください。"
  rw [TextII.intEquiv.symm_apply_apply]
  Hint "元の有理数になります。"
  Hint (hidden := true) "入力例：`exact Rat.num_div_den r`。変数名は画面に合わせてください。"
  exact Rat.num_div_den r

NewDefinition TextII.commonEnumeration
NewTheorem TextII.exercise19_9

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の有理数を取ります。 Lean：`intro r`\n2. 現在のゴールに対応する証明操作を行う。 分母と分子の番号を選びます。 Lean：`refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩`\n3. 定義上等しい具体的な式に読み替える。 共通列挙規則を展開します。 Lean：`change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r`\n4. 等式または同値を用いて書き換える。 整数の番号付けの逆写像によって分子を復元します。 Lean：`rw [TextII.intEquiv.symm_apply_apply]`\n5. 得られた証明を現在の結論に適用する。 元の有理数になります。 Lean：`exact Rat.num_div_den r`"
