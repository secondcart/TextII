import Game.Topics.Inference

World "Inference"
Level 4
Title "含意と選言：構成的な方向"

Introduction "
第3ワールドで `(P → Q) ↔ (¬ P ∨ Q)` を証明しました。今回は右から左の方向だけを取り出し、古典論理が不要な理由を考えます。選言の証明が既にあるので `rcases` で場合分けできます。
"

/-- 含意と選言：構成的な方向。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "選言と P を仮定します。`intro h hp`。"
  intro h hp
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with hnp | hq` で選言の二つの場合に分けます。"
  rcases h with hnp | hq
  Hint "第1の場合は P と ¬ P が矛盾します。 で目標を False にします。"
  Hint (hidden := true) "第1の場合は P と ¬ P が矛盾します。`exfalso` で目標を False にします。"
  exfalso
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {hnp}` でゴールを P に変えます。"
  apply hnp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で矛盾を完成させます。"
  exact hp
  Hint "第2の場合は Q の証明があります。。"
  Hint (hidden := true) "第2の場合は Q の証明があります。`exact {hq}`。"
  exact hq

Conclusion "
与えられた選言からの分岐には一般の排中律は不要です。逆の方向は任意の P について一般に古典論理を使います。両方向をまとめた定理は `TextII.impAsOr` です。
"
