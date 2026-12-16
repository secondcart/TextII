import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 12
Title "第一代表元の取り替え"

Introduction "
積を一から書き下さずに済むよう、`TextII.intMul_balance` に分配法則の計算をまとめました。`rw [TextII.intRel_iff] at h` で用意した等式が、書き換えた目標のどこに現れるかを見てください。
"

/-- 第一代表元の取り替え。 -/
Statement (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  Hint (strict := true) "仮定を交差和にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {h}`"
  rw [TextII.intRel_iff] at h
  Hint (strict := true) "分配法則で積の両辺を整理した補題を使い、仮定にある二つの交差和を見つけましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intMul_balance]`"
  rw [TextII.intMul_balance]
  Hint (strict := true) "第一因子の交差和が等しいので、片方をもう片方に置き換えると左右が一致します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}]`"
  rw [h]

NewDefinition TextII.intMulPair
NewTheorem TextII.intAddFive TextII.intMul_balance

Conclusion "
### 紙の証明
p と p′ が同値なら二つの交差和は等しい。それらを A, B と書き、q = (c,d) とする。積どうしの同値条件は展開してまとめると Ac+Bd = Bc+Ad となる。A = B より両辺は一致する。
"
