import Game.Topics.Inference

World "Inference"
Level 8
Title "同値と双方向の含意：証明項で組み立てる"

Introduction "
同値と連言は違う論理記号ですが、ともに二つの情報を持ちます。同値からは `.mp` と `.mpr`、連言からは `.1` と `.2` を取り出せます。今回は角括弧ではなく山括弧の無名コンストラクタ `⟨ , ⟩` を使い、二つの証明を組み立てます。
"

/-- 同値と双方向の含意：証明項で組み立てる。 -/
Statement (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  Hint (strict := true) "同値から二方向の含意を読み取る向きと、含意から同値を作る向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前半は P と Q が同値だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "同値から得られる順方向と逆方向を、この順で一つの連言にまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{h}.mp, {h}.mpr⟩`"
  exact ⟨h.mp, h.mpr⟩
  Hint (strict := true) "後半は二つの含意が組になっていると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "連言の第一成分は順方向、第二成分は逆方向です。この順に与えると同値ができます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{h}.1, {h}.2⟩`"
  exact ⟨h.1, h.2⟩

Conclusion "
### 証明を振り返る
同値の証明から、順方向と逆方向の含意を一つずつ取り出せます。この二つを同じ順序で組にすると同値の証明に戻せます。
"
