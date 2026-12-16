import Game.Topics.Implications

World "Implications"
Level 11
Title "対偶の定理を具体的な整数に使う"

Introduction "
既に証明した TextII.contraIff と TextII.evenOfFour を組み合わせます。偶数でなければ4の倍数でない、という命題は4の倍数ならば偶数であるという命題の対偶です。
"

/-- 対偶の定理を具体的な整数に使う。表示された命題を証明してください。 -/
Statement (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply (TextII.contraIff (4 ∣ n) (Even n)).mp` で元の命題に戻します。"
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.evenOfFour n` で証明済みの元の命題を利用します。"
  exact TextII.evenOfFour n

NewTheorem TextII.contraIff TextII.evenOfFour

Conclusion "
一般的な論理法則に具体的な命題を代入できました。証明済みの定理を組み合わせることで、同じ議論を繰り返さずに済みます。
"
