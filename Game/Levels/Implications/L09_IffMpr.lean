import Game.Topics.Implications

World "Implications"
Level 9
Title "同値から逆方向を取り出す"

Introduction "
今度は h : P ↔ Q から `h.mpr : Q → P` を取り出します。左から右は mp、右から左は mpr です。
"

/-- 同値から逆方向を取り出す。表示された命題を証明してください。 -/
Statement (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}.mpr` でゴール P を Q にします。"
  apply h.mpr
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で Q を示します。"
  exact hq

NewTheorem Iff.mpr

Conclusion "
同値を使うときは、いまのゴールと持っている仮定を見て、必要な方向を選択しましょう。
"
