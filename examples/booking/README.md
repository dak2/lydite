# Booking example

Room bookings that cannot overlap: the rules are proved in Lean, and a Ruby app keeps the times and the file.

```sh
lydite compile Booking -o out --strict
ruby app.rb   # prints expected.txt
```

- `Booking.lean` proves that a `Schedule` never holds two clashing reservations or two with one id, that `overlaps` holds exactly when two slots share an instant, and that `reserve` accepts every free slot. What `openings` returns is not proved.
- `desk.rb` turns `Time` into Unix seconds and stores the schedule as JSON, for one process at a time. Loading a file with a double booking raises `ArgumentError`.
- Loading compares all pairs of reservations: about 0.1 s for 1,000 with YJIT. In a `Fiber` it runs out of stack below 800; see [Limits](../../README.md#limits).
