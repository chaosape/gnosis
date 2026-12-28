(spec random_sum
  (entry random_sum)
  (behavior random-list-sum-v1)
  (initial heap-empty rng-closed)
  (stdout signed-decimal-lf)
  (success exit-0 heap-empty rng-closed)
  (failure exit-1 heap-empty rng-closed)
  (write-error preserves-accepted-prefix))
