import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 42
Title "0–1無限列と冪集合の濃度は等しい"

Introduction "0–1無限列と冪集合の濃度は等しい。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 0–1無限列と冪集合の濃度は等しい。 -/
Statement : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  Hint "二つの逆写像条件から作った Equiv を証人にします。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.bitsSetEquiv⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.bitsSetEquiv⟩

NewDefinition TextII.bitsSetEquiv

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 二つの逆写像条件から作った Equiv を証人にします。 Lean：`exact ⟨TextII.bitsSetEquiv⟩`"
