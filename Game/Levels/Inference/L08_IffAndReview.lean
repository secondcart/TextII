import Game.Topics.Inference

World "Inference"
Level 8
Title "同値と双方向の含意：証明項で組み立てる"

Introduction "
同値と連言は違う論理記号ですが、ともに二つの情報を持ちます。同値からは `.mp` と `.mpr`、連言からは `.1` と `.2` を取り出せます。今回は角括弧ではなく山括弧の無名コンストラクタ `⟨ , ⟩` を使い、二つの証明を組み立てます。
"

/-- 同値と双方向の含意：証明項で組み立てる。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "外側の同値を `constructor` で分けます。"
  constructor
  Hint "P ↔ Q の証明を  で仮定します。"
  Hint (hidden := true) "P ↔ Q の証明を `intro h` で仮定します。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "二方向の含意で連言を構成します。`exact ⟨{h}.mp, {h}.mpr⟩`。"
  exact ⟨h.mp, h.mpr⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向では連言を仮定します。`intro h`。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "二方向の含意から同値を構成します。`exact ⟨{h}.1, {h}.2⟩`。"
  exact ⟨h.1, h.2⟩

Conclusion "
この同値は一般の排中律を使わず証明できます。`h.mp` と `h.mpr` はタクティクではなく、同値の証明から一方向を取り出す記法です。
"
