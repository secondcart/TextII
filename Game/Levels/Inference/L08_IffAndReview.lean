import Game.Topics.Inference

World "Inference"
Level 8
Title "同値と双方向の含意：証明項で組み立てる"

Introduction "
外側の同値を `constructor` で二方向に分けます。内側では、同値から `.mp` と `.mpr` で、連言から `.1` と `.2` で、それぞれ二つの含意を取り出せます。

取り出した二つの証明は、もう一度ゴールを分けずに `⟨ , ⟩` で一度に組み立てましょう。どちらの向きの含意を先に置けばよいでしょうか。
"

/-- 同値と双方向の含意：証明項で組み立てる。 -/
Statement (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  Hint "同値から二方向の含意を読み取る向きと、含意から同値を作る向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "前半は P と Q が同値だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "同値から得られる順方向と逆方向を、この順で一つの連言にまとめます。"
  Hint (hidden := true) "入力例　`exact ⟨{h}.mp, {h}.mpr⟩`"
  exact ⟨h.mp, h.mpr⟩
  Hint "後半は二つの含意が組になっていると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "連言の第一成分は順方向、第二成分は逆方向です。この順に与えると同値ができます。"
  Hint (hidden := true) "入力例　`exact ⟨{h}.1, {h}.2⟩`"
  exact ⟨h.1, h.2⟩

Conclusion "
### 証明を振り返る
同値の証明から、順方向と逆方向の含意を一つずつ取り出せます。この二つを同じ順序で組にすると同値の証明に戻せます。
"
