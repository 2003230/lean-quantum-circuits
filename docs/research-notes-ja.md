# 量子回路設計理論の Lean 検証：先行研究調査（2026-11-30）

## 結論
- 超伝導回路の量子化・LC回路網・フォスターのリアクタンス定理を、Lean / Coq / Isabelle で形式化した例は見つからなかった。
- 最も近い先行例は arXiv:2611.31159（Zhang & Pong、2026-11-23、Lean 4 + Mathlib）。中身は直列RCローパスフィルタ1個だけ。一般の回路の形（トポロジー）・行列・LC・量子化・受動性・相反性は未着手で、今後の課題として挙げられている。コードはまだ公開されていない。
- PhysLean（現 leanprover-community/physlib）には量子調和振動子がある。電気回路は扱っていない。
- ZZ クロストークを回路グラフの構造（距離や次数）から上から抑える厳密な不等式は見つからなかった。あるのは近似式・数値手法・経験的な距離減衰の報告だけ。

## Mathlib に既にある道具
- `Matrix.IsHermitian.spectral_theorem`（Analysis/Matrix/Spectrum.lean）
- 正定値・半正定値（Analysis/Matrix/PosDef.lean、LinearAlgebra/Matrix/PosDef.lean）
- シューア補行列による半正定値性の判定（LinearAlgebra/Matrix/PosDef.lean:565 付近、SchurComplement.lean）
- エルミート行列の関数計算（行列の平方根 C^{-1/2} などに使える）：Analysis/Matrix/HermitianFunctionalCalculus.lean
- 同時対角化（可換な作用素）：Analysis/InnerProductSpace/JointEigenspace.lean

## 計画
1. LC回路網の定義：容量行列 C（正定値）と逆インダクタンス行列 L⁻¹（半正定値）。
2. 定理A：モードの周波数² は C^{-1/2} L⁻¹ C^{-1/2} の固有値で、すべて 0 以上。
3. 定理B：ハミルトニアン（エネルギーの式）は、独立な振動子の和に分解できる（ウィリアムソンの定理の特別な場合）。
4. 定理C：内部の節点を消去（クロン縮約）しても、受動性と対称性が保たれる。
5. 発展：フォスターの定理。ZZ クロストークのグラフ距離による上界（新しい定理の候補）。

## 追加調査（2回目）
- arXiv:2603.25682（2026年、Concordia大学）：Isabelle/HOL で、重み付き有向グラフのラプラシアンのクロン縮約と、抵抗回路網の消費電力を検証している。定理Cに一番近い先行例。ただし Lean ではなく、LC 回路と量子化は扱っていない。
- arXiv:2607.19727「Foundations of Machine-Checked Control Theory in Lean」：受動性の定理は「今後の課題」としている。Lean での受動性の形式化はまだない。
- ZZ クロストーク：三体の ZZZ 項が二体の ZZ を上回ることがある（PRApplied 22, 064030）。周波数の割り当てを Max-k-Cut 問題として扱う研究（arXiv:2610.06264）。回路グラフに基づく厳密な上界はやはり見つからない。リーブ＝ロビンソン型の一般論を、トランズモン格子のハミルトニアンに当てはめた例もない。

## 実装状況（2026-11-30）
- quantum-circuits/QuantumCircuits/LCNetwork.lean：定理A・B（直交性とエネルギーの分解）・C（クロン縮約）を証明済み。sorry なしで、公理は propext・Classical.choice・Quot.sound のみ。
- 定理D（モードの存在と完全性：exists_normal_modes、energy_normal_form）も証明済み。ハミルトニアンが Σ ½(p² + ω²q²) の形になる。
- quantum-circuits/QuantumCircuits/ZZLocality.lean：ZZ の距離減衰の上界（zz_graph_bound）を証明済み。|χ_ab| ≤ (Σ|c_j|)·(γ/δ)^(2·dist(a,b))。sorry なし、公理は標準の3つのみ。
  - 前提となるモデル：結合行列が配線グラフ上で疎（タイトバインディング模型）、ZZ は EPR の一次近似 χ = Σ c_j v_j² w_j² で書ける、各量子ビットの周波数が δ 以上離れている。
  - 疎の仮定は外した（mode_localization_weighted、zz_graph_bound_longrange）。遠くの量子ビットとの結合も許し、重み付きの行和 Σ_{l≠k} |M_kl| s^dist(k,l) ≤ γ < δ だけを仮定する（Combes–Thomas 型）。結論は |χ_ab| ≤ (Σ|c_j|)·s^(-2·dist(a,b))。sorry なし。
  - 残る弱点：三体の ZZZ 項と EPR の高次の項は扱っていない。
- 実データとの比較（quantum-circuits/scripts/zz_check.py）。arXiv:2512.18148 のパラメータ（4×4、α = −196.4 MHz、隣どうしの結合 J = 0.40〜1.06 MHz、2つの周波数帯 4.8／4.9 GHz）を使い、2励起までの Bose–Hubbard 模型を厳密に対角化して比べた。
  - 模型の厳密な ZZ（隣どうし）は 16.9 kHz で、測定（平均約22 kHz、外れ値を除くと約8 kHz）と同じくらい。距離2以上では、模型（0.08 kHz、0.013 kHz）が測定（約5 kHz、約2.5 kHz）より大幅に小さい。実際のチップには、筐体を介した長距離の結合がある（論文の主題）。測定値は検出された分だけの条件付き平均で、上側に偏っている。
  - 実際のチップの周波数配置（2つの帯で周波数を使い回す）では、上界の前提（他のすべての量子ビットから δ 以上離れている）が成り立たず、上界は34組中1組にしか適用できなかった。
  - 全周波数を16 MHz間隔でばらした場合：全組で適用でき、違反はなかった。ただし緩さは、距離1で約1万倍。60 MHz間隔なら約3000倍。減衰の速さは正しく捉えている。
  - EPR の一次近似は、Δ < |α| の領域で厳密な ZZ を過大評価する（例：52 kHz に対して厳密値 17 kHz）。
  - 改善の方向：(1) 周辺だけで周波数が離れていればよい形に条件を弱める。(2) 前の係数 2|α|N を、a と b を結ぶ経路の上の量子ビットだけの和に絞る。(3) 2励起の部分空間に直接 Combes–Thomas を当てはめ、EPR を経由せずに厳密な ZZ を抑える。
  - 近い先行研究：arXiv:2512.18148（スケーリング則と測定。距離1で約22kHz、距離3で約2.5kHz）。証明された上界ではない。局在化の補題そのものは古典的な手法（Agmon・Combes–Thomas 型）。
- 未着手：フォスターの定理、量子化そのもの（PhysLean の調和振動子との接続）。

## 出典
- https://arxiv.org/html/2603.25682
- https://arxiv.org/pdf/2607.19727
- https://dx.doi.org/10.1103/PhysRevApplied.22.064030
- https://arxiv.org/html/2610.06264
- https://arxiv.org/abs/2006.10062
- https://arxiv.org/abs/2611.31159
- https://github.com/gloges/PhysLean （physlib に統合）
- https://arxiv.org/abs/2010.00620 （EPR 量子化、Minev ら）
- https://arxiv.org/pdf/2312.05329 （量子電気回路の講義ノート）
- https://arxiv.org/pdf/2408.15402 （ZZ 結合の図式的解析）
- https://arxiv.org/html/2402.09145v3 （格子ハミルトニアンと不要な相互作用）
- https://journals.aps.org/prresearch/pdf/10.1103/2zb3-4vwq （ZZ の空間的な減衰、PRR 2026）
- https://en.wikipedia.org/wiki/Foster%27s_reactance_theorem
