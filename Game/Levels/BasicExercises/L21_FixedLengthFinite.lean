import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 21
Title "長さを固定すると有限"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

長さ0の列も一つ存在します。各位置には二つの値を選ぶことができます。
"

/-- 長さを固定すると有限。 -/
Statement (n : ℕ) : Finite (Fin n → Bool) := by
  Hint (strict := true) "有限型から有限型への写像の有限性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`infer_instance`"
  infer_instance

NewTheorem TextII.parityBijective

Conclusion "
### 紙の証明
長さ n の二値列では、各位置に対して二通りの選択肢がある。位置は有限個しかないので可能な列の総数も有限である。長さ 0 のときも空列が一つある。
"
