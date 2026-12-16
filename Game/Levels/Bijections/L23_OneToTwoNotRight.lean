import Game.Topics.Bijections

World "Bijections"
Level 23
Title "片側逆写像の反例：右の合成は異なる"

Introduction "左側の合成は成立しましたが、右側の合成も成立するとは限りません。"

/-- 片側逆写像の反例：右の合成は異なる。 -/
Statement : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  Hint "右側の合成が恒等写像であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "入力 true に対する二つの値を比較します。"
  Hint (hidden := true) "入力例：`have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h`。変数名は画面に合わせてください。"
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  Hint "Bool の異なるコンストラクタの等号は成立しないため矛盾します。"
  Hint (hidden := true) "入力例：`cases hbad`。変数名は画面に合わせてください。"
  cases hbad


Conclusion "片側だけでは全単射性を保証できません。写像の役割を交換すれば逆方向の反例にもなります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 右側の合成が恒等写像であると仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 入力 true に対する二つの値を比較します。 Lean：`have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h`\n3. 現在のゴールに対応する証明操作を行う。 Bool の異なるコンストラクタの等号は成立しないため矛盾します。 Lean：`cases hbad`"
