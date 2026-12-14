import Game.Topics.Bijections

World "Bijections"
Level 23
Title "片側逆写像の反例：右の合成は異なる"

Introduction "左側の合成は成立しましたが、右側の合成も成立するとは限りません。"

/-- 片側逆写像の反例：右の合成は異なる。 -/
Statement : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  Hint "右側の合成が恒等写像であると仮定します。"
  intro h
  Hint "入力 true に対する二つの値を比較します。"
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  Hint "Bool の異なるコンストラクタの等号は成立しないため矛盾します。"
  cases hbad


Conclusion "片側だけでは全単射性を保証できません。写像の役割を交換すれば逆方向の反例にもなります。"
