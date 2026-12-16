import Game.Topics.Implications

World "Implications"
Level 9
Title "同値から逆方向を取り出す"

Introduction "
今度は h : P ↔ Q から `h.mpr : Q → P` を取り出します。左から右は mp、右から左は mpr です。
"

/-- 同値から逆方向を取り出す。 -/
Statement (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  Hint (strict := true) "今回の結論は同値の左側 P です。右から左へ進む向きを選びます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}.mpr`"
  apply h.mpr
  Hint (strict := true) "同値の右側 Q が、手元の仮定にあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq

NewTheorem Iff.mpr

Conclusion "
### 紙の証明
P と Q が同値という仮定には、P から Q と Q から P の二つの向きがある。今分かっているのは Q なので、後者の含意 `h.mpr` を Q の証明に適用して P を得る。
"
